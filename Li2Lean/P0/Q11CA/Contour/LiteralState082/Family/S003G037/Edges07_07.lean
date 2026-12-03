/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082P07U : Rat := ((757142734816626244547 : Rat) / 659294436310675780625)
def q11EdgeS003G037082P07LogArgument : Rat := ((685667279296109299806541328778936647235209 : Rat) / 434669153750211723228557645666953125390625)
def q11EdgeS003G037082P07AtanArgument : Rat := ((757142734816626244547 : Rat) / 335264311268750000000)
theorem q11EdgeS003G037082P07U_exact : q11EdgeS003G037082X - pinnedEdge 7 = q11EdgeS003G037082P07U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (36 : Int) * 5274355490485406245000) * (659294436310675780625 : Int) = (757142734816626244547 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 7) = N3.frac (757142734816626244547) (659294436310675780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P07U = N3.frac (757142734816626244547) (659294436310675780625) := rfl
  have hInt9 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (757142734816626244547 : Int) * 659294436310675780625 = (757142734816626244547 : Int) * 659294436310675780625 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 7) = q11EdgeS003G037082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P07LogArgument_exact : q11EdgeS003G037082P07U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P07LogArgument := by
  have hBridge1 : q11EdgeS003G037082P07U = N3.frac (757142734816626244547) (659294436310675780625) := rfl
  have hInt2 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (757142734816626244547 : Int) * (757142734816626244547 : Int) * (434669153750211723228557645666953125390625 : Int) = (573265120885600011571814766278936647235209 : Int) * 659294436310675780625 * 659294436310675780625 := rfl
  have hBridge6 : (q11EdgeS003G037082P07U * q11EdgeS003G037082P07U) = N3.frac (573265120885600011571814766278936647235209) (434669153750211723228557645666953125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07U ^ 2) = (q11EdgeS003G037082P07U * q11EdgeS003G037082P07U) := pow_two q11EdgeS003G037082P07U
  have hBridge8 : (q11EdgeS003G037082P07U ^ 2) = N3.frac (573265120885600011571814766278936647235209) (434669153750211723228557645666953125390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((573265120885600011571814766278936647235209 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 434669153750211723228557645666953125390625) * (434669153750211723228557645666953125390625 : Int) = (685667279296109299806541328778936647235209 : Int) * 434669153750211723228557645666953125390625 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P07U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P07LogArgument = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := rfl
  have hInt23 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (685667279296109299806541328778936647235209 : Int) * 434669153750211723228557645666953125390625 = (685667279296109299806541328778936647235209 : Int) * 434669153750211723228557645666953125390625 := rfl
  have hBridge26 : ((q11EdgeS003G037082P07U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P07AtanArgument_exact : q11EdgeS003G037082P07U / q11EdgeS003G037082Y = q11EdgeS003G037082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P07U = N3.frac (757142734816626244547) (659294436310675780625) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (335264311268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (757142734816626244547 : Int) * 1054871098097081249 * (335264311268750000000 : Int) = (757142734816626244547 : Int) * 659294436310675780625 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P07U / q11EdgeS003G037082Y) = N3.frac (757142734816626244547) (335264311268750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P07AtanArgument = N3.frac (757142734816626244547) (335264311268750000000) := rfl
  have hInt10 : (335264311268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (335264311268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (757142734816626244547 : Int) * 335264311268750000000 = (757142734816626244547 : Int) * 335264311268750000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P07U / q11EdgeS003G037082Y) = q11EdgeS003G037082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P07LogK : Int := 1
def q11EdgeS003G037082P07LogDown : Rat := ((433605156857 : Rat) / 549755813888)
def q11EdgeS003G037082P07LogUp : Rat := ((867210313715 : Rat) / 1099511627776)
def q11EdgeS003G037082P07LogY : Rat := ((-116150657031 : Rat) / 983360970745)
theorem q11EdgeS003G037082P07LogK_exact : logRed q11EdgeS003G037082P07LogArgument = q11EdgeS003G037082P07LogK := by
  have hBridge1 : q11EdgeS003G037082P07LogArgument = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := rfl
  have hInt2 : (434669153750211723228557645666953125390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (36093810612273115668454483147069351240314 : Int) * 685667279296109299806541328778936647235209 + (-56936050576453608145048149700331285362985 : Int) * 434669153750211723228557645666953125390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P07LogArgument.num = (685667279296109299806541328778936647235209 : Int) ∧ q11EdgeS003G037082P07LogArgument.den = (434669153750211723228557645666953125390625 : Nat) := N3.canonical hInt2 (36093810612273115668454483147069351240314) (-56936050576453608145048149700331285362985) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 685667279296109299806541328778936647235209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (685667279296109299806541328778936647235209 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 685667279296109299806541328778936647235209 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 434669153750211723228557645666953125390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (434669153750211723228557645666953125390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 434669153750211723228557645666953125390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (685667279296109299806541328778936647235209 : Int) * 1 * (434669153750211723228557645666953125390625 : Int) = (685667279296109299806541328778936647235209 : Int) * 434669153750211723228557645666953125390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P07LogArgument / pow2z (0 : Int)) = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (434669153750211723228557645666953125390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434669153750211723228557645666953125390624 rfl
  have hInt41 : (4 : Int) * 434669153750211723228557645666953125390625 < (685667279296109299806541328778936647235209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318325222887481006505393403668997440143126 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G037082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 685667279296109299806541328778936647235209 : Int) - (Nat.log2 434669153750211723228557645666953125390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G037082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G037082P07LogDown_exact : rdn (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK) = q11EdgeS003G037082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogArgument = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := rfl
  have hInt10 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869338307500423446457115291333906250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (685667279296109299806541328778936647235209 : Int) * 1 * (869338307500423446457115291333906250781250 : Int) = (685667279296109299806541328778936647235209 : Int) * 434669153750211723228557645666953125390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK) = N3.frac (685667279296109299806541328778936647235209) (869338307500423446457115291333906250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (869338307500423446457115291333906250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867210313714 : Int) * 869338307500423446457115291333906250781250 ≤ (685667279296109299806541328778936647235209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566343543985824653203282198891167440502684 rfl
  have hInt18 : (685667279296109299806541328778936647235209 : Int) * 1099511627776 < ((867210313714 : Int)+1) * 869338307500423446457115291333906250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302994763514598793253833092442738810278565 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK)) = N3.frac (867210313714) 1099511627776 := root129_rdn_cert (867210313714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P07LogDown = N3.frac (433605156857) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867210313714 : Int) * 549755813888 = (433605156857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK)) = q11EdgeS003G037082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P07LogUp_exact : rup (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK) = q11EdgeS003G037082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogArgument = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := rfl
  have hInt10 : (434669153750211723228557645666953125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869338307500423446457115291333906250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (685667279296109299806541328778936647235209 : Int) * 1 * (869338307500423446457115291333906250781250 : Int) = (685667279296109299806541328778936647235209 : Int) * 434669153750211723228557645666953125390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK) = N3.frac (685667279296109299806541328778936647235209) (869338307500423446457115291333906250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (869338307500423446457115291333906250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867210313715 : Int)-1) * 869338307500423446457115291333906250781250 < (685667279296109299806541328778936647235209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566343543985824653203282198891167440502683 rfl
  have hInt18 : (685667279296109299806541328778936647235209 : Int) * 1099511627776 ≤ (867210313715 : Int) * 869338307500423446457115291333906250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302994763514598793253833092442738810278566 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK)) = N3.frac (867210313715) 1099511627776 := root129_rup_cert (867210313715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P07LogUp = N3.frac (867210313715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867210313715 : Int) * 1099511627776 = (867210313715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P07LogArgument / pow2z q11EdgeS003G037082P07LogK)) = q11EdgeS003G037082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P07LogY_exact : logCoordinate q11EdgeS003G037082P07LogDown = q11EdgeS003G037082P07LogY := by
  have hBridge1 : q11EdgeS003G037082P07LogDown = N3.frac (433605156857) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433605156857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-116150657031 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P07LogDown - (1 : Rat)) = N3.frac (-116150657031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433605156857 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983360970745 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P07LogDown + (1 : Rat)) = N3.frac (983360970745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116150657031 : Int) * 549755813888 * (983360970745 : Int) = (-116150657031 : Int) * 549755813888 * (983360970745 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P07LogDown - (1 : Rat)) / (q11EdgeS003G037082P07LogDown + (1 : Rat))) = N3.frac (-116150657031) (983360970745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P07LogDown = ((q11EdgeS003G037082P07LogDown - (1 : Rat)) / (q11EdgeS003G037082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P07LogDown = N3.frac (-116150657031) (983360970745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt23 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116150657031 : Int) * 983360970745 = (-116150657031 : Int) * 983360970745 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P07LogDown = q11EdgeS003G037082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P07LogH0 : Rat := ((65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932 : Rat) / 65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125)
def q11EdgeS003G037082P07LogH1 : Rat := ((67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861 : Rat) / 201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375)
def q11EdgeS003G037082P07LogH2 : Rat := ((14065396984240418464331895006276387475335410096712228975309198244725882592 : Rat) / 69625532382107287096954104686319522661434943663146445281986288977191828125)
def q11EdgeS003G037082P07LogH3 : Rat := ((10398841186814676417632577867821080075302915205847 : Rat) / 72001674117508534864384153783979630748110466798125)
def q11EdgeS003G037082P07LogH4 : Rat := ((10758405562788633112019924 : Rat) / 95732881079670325839647475)
def q11EdgeS003G037082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P07LogP1 : Rat := ((13490975128732989734961 : Rat) / 966998798784548745855025)
def q11EdgeS003G037082P07LogP2 : Rat := ((182006409924092108951413600051574197025671521 : Rat) / 935086676850760193043950049142592607118317750625)
def q11EdgeS003G037082P07LogP3 : Rat := ((2455443949555907840016050433805575199648000293917603050690835745681 : Rat) / 904227693274120611648754606315837956642012255365538250415406350353140625)
def q11EdgeS003G037082P07LogP4 : Rat := ((33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441 : Rat) / 874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625)
def q11EdgeS003G037082P07LogP5 : Rat := ((446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801 : Rat) / 845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625)
def q11EdgeS003G037082P07LogP6 : Rat := ((6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761 : Rat) / 817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625)
theorem q11EdgeS003G037082P07LogH6_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 6 0 = q11EdgeS003G037082P07LogH6 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P07LogH5_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 5 1 = q11EdgeS003G037082P07LogH5 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13490975128732989734961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 966998798784548745855025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH6)) = q11EdgeS003G037082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 5 0 q11EdgeS003G037082P07LogH6 q11EdgeS003G037082P07LogH5 q11EdgeS003G037082P07LogH6_exact hBridge32
theorem q11EdgeS003G037082P07LogH4_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 4 2 = q11EdgeS003G037082P07LogH4 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH4 = N3.frac (10758405562788633112019924) (95732881079670325839647475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10636986786630036204405275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13490975128732989734961 : Int) * (1 : Int) * (10636986786630036204405275 : Int) = (13490975128732989734961 : Int) * 966998798784548745855025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH5) = N3.frac (13490975128732989734961) (10636986786630036204405275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10636986786630036204405275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95732881079670325839647475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10636986786630036204405275 + (13490975128732989734961 : Int) * 9) * (95732881079670325839647475 : Int) = (10758405562788633112019924 : Int) * 9 * 10636986786630036204405275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH5)) = N3.frac (10758405562788633112019924) (95732881079670325839647475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95732881079670325839647475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95732881079670325839647475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10758405562788633112019924 : Int) * 95732881079670325839647475 = (10758405562788633112019924 : Int) * 95732881079670325839647475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH5)) = q11EdgeS003G037082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 4 1 q11EdgeS003G037082P07LogH5 q11EdgeS003G037082P07LogH4 q11EdgeS003G037082P07LogH5_exact hBridge32
theorem q11EdgeS003G037082P07LogH3_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 3 3 = q11EdgeS003G037082P07LogH3 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH3 = N3.frac (10398841186814676417632577867821080075302915205847) (72001674117508534864384153783979630748110466798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P07LogH4 = N3.frac (10758405562788633112019924) (95732881079670325839647475) := rfl
  have hInt19 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95732881079670325839647475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10285953445358362123483450540568518678301495256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13490975128732989734961 : Int) * (10758405562788633112019924 : Int) * (10285953445358362123483450540568518678301495256875 : Int) = (16126820208044899164161046750365913857345706996 : Int) * 966998798784548745855025 * 95732881079670325839647475 := rfl
  have hBridge23 : ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH4) = N3.frac (16126820208044899164161046750365913857345706996) (10285953445358362123483450540568518678301495256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10285953445358362123483450540568518678301495256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72001674117508534864384153783979630748110466798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10285953445358362123483450540568518678301495256875 + (16126820208044899164161046750365913857345706996 : Int) * 7) * (72001674117508534864384153783979630748110466798125 : Int) = (10398841186814676417632577867821080075302915205847 : Int) * 7 * 10285953445358362123483450540568518678301495256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH4)) = N3.frac (10398841186814676417632577867821080075302915205847) (72001674117508534864384153783979630748110466798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72001674117508534864384153783979630748110466798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72001674117508534864384153783979630748110466798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10398841186814676417632577867821080075302915205847 : Int) * 72001674117508534864384153783979630748110466798125 = (10398841186814676417632577867821080075302915205847 : Int) * 72001674117508534864384153783979630748110466798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH4)) = q11EdgeS003G037082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 3 2 q11EdgeS003G037082P07LogH4 q11EdgeS003G037082P07LogH3 q11EdgeS003G037082P07LogH4_exact hBridge32
theorem q11EdgeS003G037082P07LogH2_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 2 4 = q11EdgeS003G037082P07LogH2 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH2 = N3.frac (14065396984240418464331895006276387475335410096712228975309198244725882592) (69625532382107287096954104686319522661434943663146445281986288977191828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P07LogH3 = N3.frac (10398841186814676417632577867821080075302915205847) (72001674117508534864384153783979630748110466798125) := rfl
  have hInt19 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72001674117508534864384153783979630748110466798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13490975128732989734961 : Int) * (10398841186814676417632577867821080075302915205847 : Int) * (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) = (140290507818961044941074069012482943048421364082939918911940449287516967 : Int) * 966998798784548745855025 * 72001674117508534864384153783979630748110466798125 := rfl
  have hBridge23 : ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH3) = N3.frac (140290507818961044941074069012482943048421364082939918911940449287516967) (69625532382107287096954104686319522661434943663146445281986288977191828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69625532382107287096954104686319522661434943663146445281986288977191828125 + (140290507818961044941074069012482943048421364082939918911940449287516967 : Int) * 5) * (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) = (14065396984240418464331895006276387475335410096712228975309198244725882592 : Int) * 5 * 69625532382107287096954104686319522661434943663146445281986288977191828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH3)) = N3.frac (14065396984240418464331895006276387475335410096712228975309198244725882592) (69625532382107287096954104686319522661434943663146445281986288977191828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14065396984240418464331895006276387475335410096712228975309198244725882592 : Int) * 69625532382107287096954104686319522661434943663146445281986288977191828125 = (14065396984240418464331895006276387475335410096712228975309198244725882592 : Int) * 69625532382107287096954104686319522661434943663146445281986288977191828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH3)) = q11EdgeS003G037082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 2 3 q11EdgeS003G037082P07LogH3 q11EdgeS003G037082P07LogH2 q11EdgeS003G037082P07LogH3_exact hBridge32
theorem q11EdgeS003G037082P07LogH1_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 1 5 = q11EdgeS003G037082P07LogH1 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH1 = N3.frac (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861) (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P07LogH2 = N3.frac (14065396984240418464331895006276387475335410096712228975309198244725882592) (69625532382107287096954104686319522661434943663146445281986288977191828125) := rfl
  have hInt19 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69625532382107287096954104686319522661434943663146445281986288977191828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67327806178232447439666232065118464761865135009908524299314171596200450713791102862447895967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13490975128732989734961 : Int) * (14065396984240418464331895006276387475335410096712228975309198244725882592 : Int) * (67327806178232447439666232065118464761865135009908524299314171596200450713791102862447895967578125 : Int) = (189755920890143485082213183690856513676030139759483397850704659723317573060947202873206883698912 : Int) * 966998798784548745855025 * 69625532382107287096954104686319522661434943663146445281986288977191828125 := rfl
  have hBridge23 : ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH2) = N3.frac (189755920890143485082213183690856513676030139759483397850704659723317573060947202873206883698912) (67327806178232447439666232065118464761865135009908524299314171596200450713791102862447895967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67327806178232447439666232065118464761865135009908524299314171596200450713791102862447895967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67327806178232447439666232065118464761865135009908524299314171596200450713791102862447895967578125 + (189755920890143485082213183690856513676030139759483397850704659723317573060947202873206883698912 : Int) * 3) * (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 : Int) = (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861 : Int) * 3 * 67327806178232447439666232065118464761865135009908524299314171596200450713791102862447895967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH2)) = N3.frac (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861) (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861 : Int) * 201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 = (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861 : Int) * 201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH2)) = q11EdgeS003G037082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 1 4 q11EdgeS003G037082P07LogH2 q11EdgeS003G037082P07LogH1 q11EdgeS003G037082P07LogH2_exact hBridge32
theorem q11EdgeS003G037082P07LogH0_exact : hsum (q11EdgeS003G037082P07LogY ^ 2) 0 6 = q11EdgeS003G037082P07LogH0 := by
  have hBridge1 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt2 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge6 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge8 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P07LogH0 = N3.frac (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932) (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P07LogH1 = N3.frac (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861) (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375) := rfl
  have hInt19 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13490975128732989734961 : Int) * (67897073940902877894912871616191034302893225429186974492866285575370403432973944471067516618674861 : Int) * (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) = (305332578616821841925486789648774912417688869551626920949217219344768936050226863110988066132378573469638719089141171807 : Int) * 966998798784548745855025 * 201983418534697342318998696195355394285595405029725572897942514788601352141373308587343687902734375 := rfl
  have hBridge23 : ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH1) = N3.frac (305332578616821841925486789648774912417688869551626920949217219344768936050226863110988066132378573469638719089141171807) (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 + (305332578616821841925486789648774912417688869551626920949217219344768936050226863110988066132378573469638719089141171807 : Int) * 1) * (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) = (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932 : Int) * 1 * 65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH1)) = N3.frac (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932) (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932 : Int) * 65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 = (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932 : Int) * 65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P07LogY ^ 2) * q11EdgeS003G037082P07LogH1)) = q11EdgeS003G037082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 0 5 q11EdgeS003G037082P07LogH1 q11EdgeS003G037082P07LogH0 q11EdgeS003G037082P07LogH1_exact hBridge32
theorem q11EdgeS003G037082P07LogP0_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P07LogP0 := by
  have hBridge1 : q11EdgeS003G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P07LogP1_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P07LogP1 := by
  have hBridge1 : q11EdgeS003G037082P07LogP1 = N3.frac (13490975128732989734961) (966998798784548745855025) := rfl
  have hBridge2 : q11EdgeS003G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt4 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge8 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge10 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13490975128732989734961 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 1 * 966998798784548745855025 := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogP0 * (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13490975128732989734961 : Int) * 966998798784548745855025 = (13490975128732989734961 : Int) * 966998798784548745855025 := rfl
  have hBridge19 : (q11EdgeS003G037082P07LogP0 * (q11EdgeS003G037082P07LogY ^ 2)) = q11EdgeS003G037082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 0 q11EdgeS003G037082P07LogP0 q11EdgeS003G037082P07LogP1 q11EdgeS003G037082P07LogP0_exact hBridge19
theorem q11EdgeS003G037082P07LogP2_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P07LogP2 := by
  have hBridge1 : q11EdgeS003G037082P07LogP2 = N3.frac (182006409924092108951413600051574197025671521) (935086676850760193043950049142592607118317750625) := rfl
  have hBridge2 : q11EdgeS003G037082P07LogP1 = N3.frac (13490975128732989734961) (966998798784548745855025) := rfl
  have hBridge3 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt4 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge8 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge10 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge9.trans hBridge8
  have hInt11 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (935086676850760193043950049142592607118317750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13490975128732989734961 : Int) * (13490975128732989734961 : Int) * (935086676850760193043950049142592607118317750625 : Int) = (182006409924092108951413600051574197025671521 : Int) * 966998798784548745855025 * 966998798784548745855025 := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogP1 * (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (182006409924092108951413600051574197025671521) (935086676850760193043950049142592607118317750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (935086676850760193043950049142592607118317750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (935086676850760193043950049142592607118317750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182006409924092108951413600051574197025671521 : Int) * 935086676850760193043950049142592607118317750625 = (182006409924092108951413600051574197025671521 : Int) * 935086676850760193043950049142592607118317750625 := rfl
  have hBridge19 : (q11EdgeS003G037082P07LogP1 * (q11EdgeS003G037082P07LogY ^ 2)) = q11EdgeS003G037082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 1 q11EdgeS003G037082P07LogP1 q11EdgeS003G037082P07LogP2 q11EdgeS003G037082P07LogP1_exact hBridge19
theorem q11EdgeS003G037082P07LogP3_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P07LogP3 := by
  have hBridge1 : q11EdgeS003G037082P07LogP3 = N3.frac (2455443949555907840016050433805575199648000293917603050690835745681) (904227693274120611648754606315837956642012255365538250415406350353140625) := rfl
  have hBridge2 : q11EdgeS003G037082P07LogP2 = N3.frac (182006409924092108951413600051574197025671521) (935086676850760193043950049142592607118317750625) := rfl
  have hBridge3 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt4 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge8 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge10 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge9.trans hBridge8
  have hInt11 : (935086676850760193043950049142592607118317750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (904227693274120611648754606315837956642012255365538250415406350353140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182006409924092108951413600051574197025671521 : Int) * (13490975128732989734961 : Int) * (904227693274120611648754606315837956642012255365538250415406350353140625 : Int) = (2455443949555907840016050433805575199648000293917603050690835745681 : Int) * 935086676850760193043950049142592607118317750625 * 966998798784548745855025 := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogP2 * (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (2455443949555907840016050433805575199648000293917603050690835745681) (904227693274120611648754606315837956642012255365538250415406350353140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (904227693274120611648754606315837956642012255365538250415406350353140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (904227693274120611648754606315837956642012255365538250415406350353140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2455443949555907840016050433805575199648000293917603050690835745681 : Int) * 904227693274120611648754606315837956642012255365538250415406350353140625 = (2455443949555907840016050433805575199648000293917603050690835745681 : Int) * 904227693274120611648754606315837956642012255365538250415406350353140625 := rfl
  have hBridge19 : (q11EdgeS003G037082P07LogP2 * (q11EdgeS003G037082P07LogY ^ 2)) = q11EdgeS003G037082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 2 q11EdgeS003G037082P07LogP2 q11EdgeS003G037082P07LogP3 q11EdgeS003G037082P07LogP2_exact hBridge19
theorem q11EdgeS003G037082P07LogP4_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P07LogP4 := by
  have hBridge1 : q11EdgeS003G037082P07LogP4 = N3.frac (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441) (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625) := rfl
  have hBridge2 : q11EdgeS003G037082P07LogP3 = N3.frac (2455443949555907840016050433805575199648000293917603050690835745681) (904227693274120611648754606315837956642012255365538250415406350353140625) := rfl
  have hBridge3 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt4 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge8 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge10 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge9.trans hBridge8
  have hInt11 : (904227693274120611648754606315837956642012255365538250415406350353140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2455443949555907840016050433805575199648000293917603050690835745681 : Int) * (13490975128732989734961 : Int) * (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 : Int) = (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441 : Int) * 904227693274120611648754606315837956642012255365538250415406350353140625 * 966998798784548745855025 := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogP3 * (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441) (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441 : Int) * 874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 = (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441 : Int) * 874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 := rfl
  have hBridge19 : (q11EdgeS003G037082P07LogP3 * (q11EdgeS003G037082P07LogY ^ 2)) = q11EdgeS003G037082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 3 q11EdgeS003G037082P07LogP3 q11EdgeS003G037082P07LogP4 q11EdgeS003G037082P07LogP3_exact hBridge19
theorem q11EdgeS003G037082P07LogP5_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P07LogP5 := by
  have hBridge1 : q11EdgeS003G037082P07LogP5 = N3.frac (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801) (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625) := rfl
  have hBridge2 : q11EdgeS003G037082P07LogP4 = N3.frac (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441) (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625) := rfl
  have hBridge3 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt4 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge8 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge10 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge9.trans hBridge8
  have hInt11 : (874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33126333253456654524913315464569732203645963960373214834179302223013985163346300990453441 : Int) * (13490975128732989734961 : Int) * (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 : Int) = (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801 : Int) * 874387093223798018696964052793746295608638117011799016874210020729875983295988348862959687890625 * 966998798784548745855025 := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogP4 * (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801) (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801 : Int) * 845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 = (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801 : Int) * 845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 := rfl
  have hBridge19 : (q11EdgeS003G037082P07LogP4 * (q11EdgeS003G037082P07LogY ^ 2)) = q11EdgeS003G037082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 4 q11EdgeS003G037082P07LogP4 q11EdgeS003G037082P07LogP5 q11EdgeS003G037082P07LogP4_exact hBridge19
theorem q11EdgeS003G037082P07LogP6_exact : (q11EdgeS003G037082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P07LogP6 := by
  have hBridge1 : q11EdgeS003G037082P07LogP6 = N3.frac (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761) (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625) := rfl
  have hBridge2 : q11EdgeS003G037082P07LogP5 = N3.frac (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801) (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625) := rfl
  have hBridge3 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hInt4 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge8 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge10 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge9.trans hBridge8
  have hInt11 : (845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446906538028504308453375149325845974854883081300832620526504931231025383335264903012486729427867647509800450801 : Int) * (13490975128732989734961 : Int) * (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 : Int) = (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761 : Int) * 845531268820125926455297329386628793636324826875521973398488682124253907569208421247557520165399168575483648154306640625 * 966998798784548745855025 := rfl
  have hBridge15 : (q11EdgeS003G037082P07LogP5 * (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761) (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761 : Int) * 817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 = (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761 : Int) * 817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 := rfl
  have hBridge19 : (q11EdgeS003G037082P07LogP5 * (q11EdgeS003G037082P07LogY ^ 2)) = q11EdgeS003G037082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07LogY ^ 2) 5 q11EdgeS003G037082P07LogP5 q11EdgeS003G037082P07LogP6 q11EdgeS003G037082P07LogP5_exact hBridge19
def q11EdgeS003G037082P07LogPositive : QI := ⟨((125291361773 : Rat) / 274877906944), ((250582723549 : Rat) / 549755813888)⟩
theorem q11EdgeS003G037082P07LogPositive_exact : logPos q11EdgeS003G037082P07LogArgument q11EdgeS003G037082P07LogK = q11EdgeS003G037082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P07LogArgument q11EdgeS003G037082P07LogK q11EdgeS003G037082P07LogDown q11EdgeS003G037082P07LogUp q11EdgeS003G037082P07LogY q11EdgeS003G037082P07LogH0 q11EdgeS003G037082P07LogP6 q11EdgeS003G037082P07LogPositive
    q11EdgeS003G037082P07LogDown_exact q11EdgeS003G037082P07LogUp_exact q11EdgeS003G037082P07LogY_exact q11EdgeS003G037082P07LogH0_exact q11EdgeS003G037082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P07LogDown = N3.frac (433605156857) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082P07LogUp = N3.frac (867210313715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P07LogY = N3.frac (-116150657031) (983360970745) := rfl
  have hBridge7 : q11EdgeS003G037082P07LogH0 = N3.frac (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932) (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125) := rfl
  have hBridge8 : q11EdgeS003G037082P07LogP6 = N3.frac (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761) (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433605156857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433605156856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983360970745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983360970744 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116150657031 : Int) * 1 < (0 : Int) * 983360970745 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116150657030 rfl
  have hBridge16 : q11EdgeS003G037082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082P07LogY) = N3.frac (116150657031) (983360970745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116150657031) (983360970745))
  have hInt18 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116150657031 : Int) * (65411240277766518178983381152419192022414700538966818872632845742912319818879275299172917118868114553781879626970752499932 : Int) * (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) = (-7597558535475192027702125376483391108537621146754105829964275737870537258387230744068063414237439032457938704534806091087587582821892 : Int) * 983360970745 * 65105907699149696337057894362770417109997011669415191951683628523567550882829048436061929052735735980312240907881611328125 := rfl
  have hBridge22 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0) = N3.frac (-7597558535475192027702125376483391108537621146754105829964275737870537258387230744068063414237439032457938704534806091087587582821892) (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7597558535475192027702125376483391108537621146754105829964275737870537258387230744068063414237439032457938704534806091087587582821892 : Int) * (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) = (-15195117070950384055404250752966782217075242293508211659928551475741074516774461488136126828474878064915877409069612182175175165643784 : Int) * 1 * 64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) = N3.frac (-15195117070950384055404250752966782217075242293508211659928551475741074516774461488136126828474878064915877409069612182175175165643784) (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (804023189709696393200237534021000092303836700183359865997935834958475126266742275196445002369965934161531804773101319389368187099587321336936241392822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116150657031 : Int) * (6029204989410715685247175727724760056856396698113524189413480609635459806331413319023969987605276120907451444115073881610623310153761 : Int) * (804023189709696393200237534021000092303836700183359865997935834958475126266742275196445002369965934161531804773101319389368187099587321336936241392822265625 : Int) = (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * 983360970745 * 817627721283837145624946717714874109358087995613232757515358201179708471028557767835924447288366774340961038843228998046528716260645801025390625 := rfl
  have hBridge32 : ((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) = N3.frac (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591) (804023189709696393200237534021000092303836700183359865997935834958475126266742275196445002369965934161531804773101319389368187099587321336936241392822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983360970745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116150657031 : Int) * (-116150657031 : Int) * (966998798784548745855025 : Int) = (13490975128732989734961 : Int) * 983360970745 * 983360970745 := rfl
  have hBridge37 : (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) = N3.frac (13490975128732989734961) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082P07LogY ^ 2) = (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogY) := pow_two q11EdgeS003G037082P07LogY
  have hBridge39 : (q11EdgeS003G037082P07LogY ^ 2) = N3.frac (13490975128732989734961) (966998798784548745855025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 966998798784548745855025 - (13490975128732989734961 : Int) * 1) * (966998798784548745855025 : Int) = (953507823655815756120064 : Int) * 1 * 966998798784548745855025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2)) = N3.frac (953507823655815756120064) (966998798784548745855025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (804023189709696393200237534021000092303836700183359865997935834958475126266742275196445002369965934161531804773101319389368187099587321336936241392822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (966998798784548745855025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (792805950485684855844976544739137621145009694228351053056560659026490204432415144146366401450657455259178178147610649371041899466405569115665203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (953507823655815756120064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * 966998798784548745855025 * (792805950485684855844976544739137621145009694228351053056560659026490204432415144146366401450657455259178178147610649371041899466405569115665203200000000000 : Int) = (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * 804023189709696393200237534021000092303836700183359865997935834958475126266742275196445002369965934161531804773101319389368187099587321336936241392822265625 * (953507823655815756120064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))) = N3.frac (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591) (792805950485684855844976544739137621145009694228351053056560659026490204432415144146366401450657455259178178147610649371041899466405569115665203200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (792805950485684855844976544739137621145009694228351053056560659026490204432415144146366401450657455259178178147610649371041899466405569115665203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * (396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 : Int) = (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * 1 * 792805950485684855844976544739137621145009694228351053056560659026490204432415144146366401450657455259178178147610649371041899466405569115665203200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2)))) = N3.frac (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591) (396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G037082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G037082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867210313715 : Int) * 549755813888 - (433605156857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G037082P07LogUp - q11EdgeS003G037082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867210313714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433605156857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (867210313714 : Int) = (1 : Int) * 1099511627776 * (433605156857 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082P07LogUp - q11EdgeS003G037082P07LogDown) / q11EdgeS003G037082P07LogDown) = N3.frac (1) (867210313714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6104605818739773390006319394491359682816574645558303108535517074503974574129596609927021291170062405495671971736602000157022625891322882190622064640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15195117070950384055404250752966782217075242293508211659928551475741074516774461488136126828474878064915877409069612182175175165643784 : Int) * 396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 - (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * 64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125) * (6104605818739773390006319394491359682816574645558303108535517074503974574129596609927021291170062405495671971736602000157022625891322882190622064640000000000 : Int) = (-1448866300862508003551841106994976192309656454373622889669963704396453936092611531563295572628173999786565153629121597079986467585613295457352139055156379519 : Int) * 64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 * 396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) = N3.frac (-1448866300862508003551841106994976192309656454373622889669963704396453936092611531563295572628173999786565153629121597079986467585613295457352139055156379519) (6104605818739773390006319394491359682816574645558303108535517074503974574129596609927021291170062405495671971736602000157022625891322882190622064640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6104605818739773390006319394491359682816574645558303108535517074503974574129596609927021291170062405495671971736602000157022625891322882190622064640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1448866300862508003551841106994976192309656454373622889669963704396453936092611531563295572628173999786565153629121597079986467585613295457352139055156379519 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6104605818739773390006319394491359682816574645558303108535517074503974574129596609927021291170062405495671971736602000157022625891322882190622064640000000000) * (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 : Int) = (135865430216152464336579120671268009528034140692499038259760010959971629920616894426390479411586613656257022431524274686503877370569202326305487997046750314528914781 : Int) * 6104605818739773390006319394491359682816574645558303108535517074503974574129596609927021291170062405495671971736602000157022625891322882190622064640000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogK : Rat) * L2.lo)) = N3.frac (135865430216152464336579120671268009528034140692499038259760010959971629920616894426390479411586613656257022431524274686503877370569202326305487997046750314528914781) (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15195117070950384055404250752966782217075242293508211659928551475741074516774461488136126828474878064915877409069612182175175165643784 : Int) * 396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 + (700296120894638024353396854412346443330695392901064792827287467337737085901185670739458525698377747725575481177695609720181405983803433785743591 : Int) * 64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125) * (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 : Int) = (-7244331504204694415141431279224457845968780919595187357843054543886867410493046146587695269846993385975275594995869361298567214031158540765254966472777384581 : Int) * 64022608596270214801081221717839580556855218839285216184058124082059357946720954821970482618235531631551869427380761437159788720703125 * 396402975242842427922488272369568810572504847114175526528280329513245102216207572073183200725328727629589089073805324685520949733202784557832601600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) = N3.frac (-7244331504204694415141431279224457845968780919595187357843054543886867410493046146587695269846993385975275594995869361298567214031158540765254966472777384581) (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867210313714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7244331504204694415141431279224457845968780919595187357843054543886867410493046146587695269846993385975275594995869361298567214031158540765254966472777384581 : Int) * 867210313714 + (1 : Int) * 30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000) * (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 : Int) = (-7244331504169497613845355882085316854900896639497132876752282949195434506877615111360568970788016525159575363113285194781029599015199596549998697672777384581 : Int) * 30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 * 867210313714 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogUp - q11EdgeS003G037082P07LogDown) / q11EdgeS003G037082P07LogDown)) = N3.frac (-7244331504169497613845355882085316854900896639497132876752282949195434506877615111360568970788016525159575363113285194781029599015199596549998697672777384581) (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7244331504169497613845355882085316854900896639497132876752282949195434506877615111360568970788016525159575363113285194781029599015199596549998697672777384581 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000) * (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 : Int) = (135865430217549362812598385143760812004571418322806053591904722346833218681633692588777479071972370070543013754650965142034942788260119228039346500293441012038222499 : Int) * 30523029093698866950031596972456798414082873227791515542677585372519872870647983049635106455850312027478359858683010000785113129456614410953110323200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogUp - q11EdgeS003G037082P07LogDown) / q11EdgeS003G037082P07LogDown)) + ((q11EdgeS003G037082P07LogK : Rat) * L2.hi)) = N3.frac (135865430217549362812598385143760812004571418322806053591904722346833218681633692588777479071972370070543013754650965142034942788260119228039346500293441012038222499) (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (501165447092 : Int) * 298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 ≤ (135865430216152464336579120671268009528034140692499038259760010959971629920616894426390479411586613656257022431524274686503877370569202326305487997046750314528914781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40946678138634015828421812929376491762462286648162828831867955753422362041696478408967858747934114907835080191230965020313348008961166420521263098727073476096557056 rfl
  have hInt115 : (135865430216152464336579120671268009528034140692499038259760010959971629920616894426390479411586613656257022431524274686503877370569202326305487997046750314528914781 : Int) * 1099511627776 < ((501165447092 : Int)+1) * 298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257129777854518981730480501254771930250065772216988690139592838900092021460725231060124977734979088485508277803720304518603772395888583686442704901272926523903442943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogK : Rat) * L2.lo))) = N3.frac (501165447092) 1099511627776 := root129_rdn_cert (501165447092 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((501165447098 : Int)-1) * 298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 < (135865430217549362812598385143760812004571418322806053591904722346833218681633692588777479071972370070543013754650965142034942788260119228039346500293441012038222499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86470515378624208918717469430180556942320370801026148132471901120937244935363505315005895489991438425957706849119297266609135860057815523729292802382831405156532223 rfl
  have hInt119 : (135865430217549362812598385143760812004571418322806053591904722346833218681633692588777479071972370070543013754650965142034942788260119228039346500293441012038222499 : Int) * 1099511627776 ≤ (501165447098 : Int) * 298076455993152997558902314184148422012528058865151518971460794653514383502421709469092836482913203393343357994951269538917120404849750106963968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211605940614528788640184844753967865070207688064125370838988893532577138567058204154086940992921764967385651145831972272307984544791934583234675197617168594843467776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogUp - q11EdgeS003G037082P07LogDown) / q11EdgeS003G037082P07LogDown)) + ((q11EdgeS003G037082P07LogK : Rat) * L2.hi))) = N3.frac (501165447098) 1099511627776 := root129_rup_cert (501165447098 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082P07LogPositive.lo = N3.frac (125291361773) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G037082P07LogPositive.hi = N3.frac (250582723549) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (501165447092 : Int) * 274877906944 = (125291361773 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogK : Rat) * L2.lo))) = q11EdgeS003G037082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (501165447098 : Int) * 549755813888 = (250582723549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082P07LogY * q11EdgeS003G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P07LogY) * q11EdgeS003G037082P07LogP6) / ((1 : Rat) - (q11EdgeS003G037082P07LogY ^ 2))))) + ((q11EdgeS003G037082P07LogUp - q11EdgeS003G037082P07LogDown) / q11EdgeS003G037082P07LogDown)) + ((q11EdgeS003G037082P07LogK : Rat) * L2.hi))) = q11EdgeS003G037082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082P07LogValue : QI := ⟨((125291361773 : Rat) / 274877906944), ((250582723549 : Rat) / 549755813888)⟩
theorem q11EdgeS003G037082P07LogValue_exact : logI q11EdgeS003G037082P07LogArgument = q11EdgeS003G037082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P07LogArgument q11EdgeS003G037082P07LogK q11EdgeS003G037082P07LogPositive q11EdgeS003G037082P07LogValue q11EdgeS003G037082P07LogK_exact q11EdgeS003G037082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P07LogArgument = N3.frac (685667279296109299806541328778936647235209) (434669153750211723228557645666953125390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434669153750211723228557645666953125390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434669153750211723228557645666953125390624 rfl
  have hInt7 : (0 : Int) * 434669153750211723228557645666953125390625 < (685667279296109299806541328778936647235209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685667279296109299806541328778936647235208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P07LogPositive.lo = N3.frac (125291361773) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G037082P07LogPositive.hi = N3.frac (250582723549) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G037082P07LogValue.lo = N3.frac (125291361773) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G037082P07LogValue.hi = N3.frac (250582723549) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125291361773 : Int) * 274877906944 = (125291361773 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G037082P07LogPositive.lo = q11EdgeS003G037082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250582723549 : Int) * 549755813888 = (250582723549 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G037082P07LogPositive.hi = q11EdgeS003G037082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P07AtanMagnitude : Rat := ((757142734816626244547 : Rat) / 335264311268750000000)
def q11EdgeS003G037082P07AtanReduced : Rat := ((335264311268750000000 : Rat) / 757142734816626244547)
def q11EdgeS003G037082P07AtanRatio : Rat := ((-86614112279126244547 : Rat) / 1849549780902002489094)
def q11EdgeS003G037082P07AtanDown : Rat := ((-1609060901 : Rat) / 34359738368)
def q11EdgeS003G037082P07AtanUp : Rat := ((-51489948831 : Rat) / 1099511627776)
def q11EdgeS003G037082P07AtanIndex : Nat := 2
theorem q11EdgeS003G037082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P07AtanArgument = q11EdgeS003G037082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P07AtanArgument = N3.frac (757142734816626244547) (335264311268750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (335264311268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335264311268749999999 rfl
  have hInt5 : (0 : Int) * 335264311268750000000 ≤ (757142734816626244547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757142734816626244547 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P07AtanMagnitude = N3.frac (757142734816626244547) (335264311268750000000) := rfl
  have hInt8 : (335264311268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (335264311268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (757142734816626244547 : Int) * 335264311268750000000 = (757142734816626244547 : Int) * 335264311268750000000 := rfl
  have hBridge11 : q11EdgeS003G037082P07AtanArgument = q11EdgeS003G037082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P07AtanMagnitude = q11EdgeS003G037082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P07AtanMagnitude = N3.frac (757142734816626244547) (335264311268750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (335264311268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335264311268749999999 rfl
  have hInt5 : (1 : Int) * 335264311268750000000 < (757142734816626244547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421878423547876244546 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (335264311268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 335264311268750000000 * (757142734816626244547 : Int) = (335264311268750000000 : Int) * 1 * (757142734816626244547 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P07AtanMagnitude) = N3.frac (335264311268750000000) (757142734816626244547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P07AtanReduced = N3.frac (335264311268750000000) (757142734816626244547) := rfl
  have hInt14 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (335264311268750000000 : Int) * 757142734816626244547 = (335264311268750000000 : Int) * 757142734816626244547 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P07AtanMagnitude) = q11EdgeS003G037082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P07AtanIndex_exact : atIdx q11EdgeS003G037082P07AtanReduced = q11EdgeS003G037082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P07AtanReduced = N3.frac (335264311268750000000) (757142734816626244547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (757142734816626244547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757142734816626244546 rfl
  have hInt12 : (1 : Int) * 757142734816626244547 ≤ (335264311268750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1924971755333373755453 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (757142734816626244547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757142734816626244546 rfl
  have hInt24 : (3 : Int) * 757142734816626244547 ≤ (335264311268750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410686285700121266359 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (757142734816626244547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757142734816626244546 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (335264311268750000000 : Int) * 8 < (5 : Int) * 757142734816626244547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103599183933131222734 rfl
  have hBridge37 : q11EdgeS003G037082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G037082P07AtanIndex]
theorem q11EdgeS003G037082P07AtanRatio_exact : (q11EdgeS003G037082P07AtanReduced - (q11EdgeS003G037082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P07AtanReduced * ((q11EdgeS003G037082P07AtanIndex : Rat) / 4)) = q11EdgeS003G037082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P07AtanReduced = N3.frac (335264311268750000000) (757142734816626244547) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G037082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G037082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1514285469633252489094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((335264311268750000000 : Int) * 2 - (1 : Int) * 757142734816626244547) * (1514285469633252489094 : Int) = (-86614112279126244547 : Int) * 757142734816626244547 * 2 := rfl
  have hBridge16 : (q11EdgeS003G037082P07AtanReduced - ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-86614112279126244547) (1514285469633252489094) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335264311268750000000 : Int) * (1 : Int) * (757142734816626244547 : Int) = (167632155634375000000 : Int) * 757142734816626244547 * 2 := rfl
  have hBridge22 : (q11EdgeS003G037082P07AtanReduced * ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (167632155634375000000) (757142734816626244547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 757142734816626244547 + (167632155634375000000 : Int) * 1) * (757142734816626244547 : Int) = (924774890451001244547 : Int) * 1 * 757142734816626244547 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P07AtanReduced * ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (924774890451001244547) (757142734816626244547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1514285469633252489094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (757142734816626244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1849549780902002489094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (924774890451001244547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-86614112279126244547 : Int) * 757142734816626244547 * (1849549780902002489094 : Int) = (-86614112279126244547 : Int) * 1514285469633252489094 * (924774890451001244547 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P07AtanReduced - ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P07AtanReduced * ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-86614112279126244547) (1849549780902002489094) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P07AtanRatio = N3.frac (-86614112279126244547) (1849549780902002489094) := rfl
  have hInt35 : (1849549780902002489094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1849549780902002489094 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-86614112279126244547 : Int) * 1849549780902002489094 = (-86614112279126244547 : Int) * 1849549780902002489094 := rfl
  have hBridge38 : ((q11EdgeS003G037082P07AtanReduced - ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P07AtanReduced * ((q11EdgeS003G037082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P07AtanDown_exact : rdn q11EdgeS003G037082P07AtanRatio = q11EdgeS003G037082P07AtanDown := by
  have hBridge1 : q11EdgeS003G037082P07AtanRatio = N3.frac (-86614112279126244547) (1849549780902002489094) := rfl
  have hInt2 : 0 < (1849549780902002489094 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51489948832 : Int) * 1849549780902002489094 ≤ (-86614112279126244547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485592560912884300736 rfl
  have hInt4 : (-86614112279126244547 : Int) * 1099511627776 < ((-51489948832 : Int)+1) * 1849549780902002489094 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1363957219989118188357 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P07AtanRatio) = N3.frac (-51489948832) 1099511627776 := root129_rdn_cert (-51489948832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51489948832 : Int) * 34359738368 = (-1609060901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P07AtanRatio) = q11EdgeS003G037082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P07AtanUp_exact : rup q11EdgeS003G037082P07AtanRatio = q11EdgeS003G037082P07AtanUp := by
  have hBridge1 : q11EdgeS003G037082P07AtanRatio = N3.frac (-86614112279126244547) (1849549780902002489094) := rfl
  have hInt2 : 0 < (1849549780902002489094 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51489948831 : Int)-1) * 1849549780902002489094 < (-86614112279126244547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485592560912884300735 rfl
  have hInt4 : (-86614112279126244547 : Int) * 1099511627776 ≤ (-51489948831 : Int) * 1849549780902002489094 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1363957219989118188358 rfl
  have hBridge5 : (rup q11EdgeS003G037082P07AtanRatio) = N3.frac (-51489948831) 1099511627776 := root129_rup_cert (-51489948831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P07AtanUp = N3.frac (-51489948831) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51489948831 : Int) * 1099511627776 = (-51489948831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P07AtanRatio) = q11EdgeS003G037082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P07AtanH0 : Rat := ((1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931 : Rat) / (495 * 2 ^ 350))
def q11EdgeS003G037082P07AtanH1 : Rat := ((320119253320904805109261994298032702710345735143080706447065498786520994957856397156749 : Rat) / (495 * 2 ^ 280))
def q11EdgeS003G037082P07AtanH2 : Rat := ((162650202788445286362606293217334793246425037179198928710611128491 : Rat) / (495 * 2 ^ 210))
def q11EdgeS003G037082P07AtanH3 : Rat := ((137750921745485836117123141325200278274210639 : Rat) / (693 * 2 ^ 140))
def q11EdgeS003G037082P07AtanH4 : Rat := ((12963206135043381951455 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G037082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P07AtanP1 : Rat := ((2589076983126931801 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G037082P07AtanP2 : Rat := ((6703319624557654697775784448105103601 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G037082P07AtanP3 : Rat := ((17355410550485289767096851748483072712365287620366515401 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G037082P07AtanP4 : Rat := ((44934493988979776734343388847905302658565301103460267976180241262943167201 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G037082P07AtanP5 : Rat := ((116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G037082P07AtanP6 : Rat := ((301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G037082P07AtanH6_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 6 0 = q11EdgeS003G037082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P07AtanH5_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 5 1 = q11EdgeS003G037082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2589076983126931801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH6)) = q11EdgeS003G037082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P07AtanDown ^ 2) 5 0 q11EdgeS003G037082P07AtanH6 q11EdgeS003G037082P07AtanH5 q11EdgeS003G037082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c8428c2e4409919 : q11EdgeS003G037082P07AtanH4 = N3.frac (12963206135043381951455) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanH4_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 4 2 = q11EdgeS003G037082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH4 = N3.frac (12963206135043381951455) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_2c8428c2e4409919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2589076983126931801 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2589076983126931801 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH5) = N3.frac (-2589076983126931801) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2589076983126931801 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12963206135043381951455 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH5)) = N3.frac (12963206135043381951455) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12963206135043381951455 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12963206135043381951455 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH5)) = q11EdgeS003G037082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P07AtanDown ^ 2) 4 1 q11EdgeS003G037082P07AtanH5 q11EdgeS003G037082P07AtanH4 q11EdgeS003G037082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3a60c98689cfa1ee : q11EdgeS003G037082P07AtanH3 = N3.frac (137750921745485836117123141325200278274210639) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanH3_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 3 3 = q11EdgeS003G037082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH3 = N3.frac (137750921745485836117123141325200278274210639) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3a60c98689cfa1ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P07AtanH4 = N3.frac (12963206135043381951455) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_2c8428c2e4409919
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2589076983126931801 : Int) * (12963206135043381951455 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-33562738631770653018445069544494077720455 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH4) = N3.frac (-33562738631770653018445069544494077720455) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-33562738631770653018445069544494077720455 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137750921745485836117123141325200278274210639 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH4)) = N3.frac (137750921745485836117123141325200278274210639) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137750921745485836117123141325200278274210639 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137750921745485836117123141325200278274210639 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH4)) = q11EdgeS003G037082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P07AtanDown ^ 2) 3 2 q11EdgeS003G037082P07AtanH4 q11EdgeS003G037082P07AtanH3 q11EdgeS003G037082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d97d620669da5f07 : q11EdgeS003G037082P07AtanH2 = N3.frac (162650202788445286362606293217334793246425037179198928710611128491) (((495 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanH2_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 2 4 = q11EdgeS003G037082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH2 = N3.frac (162650202788445286362606293217334793246425037179198928710611128491) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d97d620669da5f07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P07AtanH3 = N3.frac (137750921745485836117123141325200278274210639) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3a60c98689cfa1ee
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2589076983126931801 : Int) * (137750921745485836117123141325200278274210639 : Int) * (((99 * 2 ^ 210 : Nat) : Int) : Int) = (-50949677270822362147131171168581349373162703705095552180232977 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH3) = N3.frac (-50949677270822362147131171168581349373162703705095552180232977) (((99 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 210 : Nat) : Int) + (-50949677270822362147131171168581349373162703705095552180232977 : Int) * 5) * (((495 * 2 ^ 210 : Nat) : Int) : Int) = (162650202788445286362606293217334793246425037179198928710611128491 : Int) * 5 * ((99 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH3)) = N3.frac (162650202788445286362606293217334793246425037179198928710611128491) (((495 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (162650202788445286362606293217334793246425037179198928710611128491 : Int) * ((495 * 2 ^ 210 : Nat) : Int) = (162650202788445286362606293217334793246425037179198928710611128491 : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH3)) = q11EdgeS003G037082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P07AtanDown ^ 2) 2 3 q11EdgeS003G037082P07AtanH3 q11EdgeS003G037082P07AtanH2 q11EdgeS003G037082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0942d4b2d60ea0c0 : q11EdgeS003G037082P07AtanH1 = N3.frac (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749) (((495 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanH1_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 1 5 = q11EdgeS003G037082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH1 = N3.frac (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0942d4b2d60ea0c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P07AtanH2 = N3.frac (162650202788445286362606293217334793246425037179198928710611128491) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d97d620669da5f07
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2589076983126931801 : Int) * (162650202788445286362606293217334793246425037179198928710611128491 : Int) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (-421113896340491592449220327847916885651393300522314559483548820398212101003005042291 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH2) = N3.frac (-421113896340491592449220327847916885651393300522314559483548820398212101003005042291) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 280 : Nat) : Int) + (-421113896340491592449220327847916885651393300522314559483548820398212101003005042291 : Int) * 3) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749 : Int) * 3 * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH2)) = N3.frac (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749 : Int) * ((495 * 2 ^ 280 : Nat) : Int) = (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749 : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH2)) = q11EdgeS003G037082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P07AtanDown ^ 2) 1 4 q11EdgeS003G037082P07AtanH2 q11EdgeS003G037082P07AtanH1 q11EdgeS003G037082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a45233d9a8d01ab2 : q11EdgeS003G037082P07AtanH0 = N3.frac (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931) (((495 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanH0_exact : hsum (-q11EdgeS003G037082P07AtanDown ^ 2) 0 6 = q11EdgeS003G037082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge8 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (-2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P07AtanH0 = N3.frac (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a45233d9a8d01ab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P07AtanH1 = N3.frac (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0942d4b2d60ea0c0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2589076983126931801 : Int) * (320119253320904805109261994298032702710345735143080706447065498786520994957856397156749 : Int) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (-828813390628934257001288707415786339485738880543086234267857217559274273617581477312158110598744429874949 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH1) = N3.frac (-828813390628934257001288707415786339485738880543086234267857217559274273617581477312158110598744429874949) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 350 : Nat) : Int) + (-828813390628934257001288707415786339485738880543086234267857217559274273617581477312158110598744429874949 : Int) * 1) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931 : Int) * 1 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH1)) = N3.frac (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931 : Int) * ((495 * 2 ^ 350 : Nat) : Int) = (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931 : Int) * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P07AtanDown ^ 2)) * q11EdgeS003G037082P07AtanH1)) = q11EdgeS003G037082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P07AtanDown ^ 2) 0 5 q11EdgeS003G037082P07AtanH1 q11EdgeS003G037082P07AtanH0 q11EdgeS003G037082P07AtanH1_exact hBridge33
theorem q11EdgeS003G037082P07AtanP0_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e0655bca12f5d693 : q11EdgeS003G037082P07AtanP1 = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanP1_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP1 = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e0655bca12f5d693
  have hBridge2 : q11EdgeS003G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge10 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2589076983126931801 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07AtanP0 * (q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2589076983126931801 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2589076983126931801 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P07AtanP0 * (q11EdgeS003G037082P07AtanDown ^ 2)) = q11EdgeS003G037082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07AtanDown ^ 2) 0 q11EdgeS003G037082P07AtanP0 q11EdgeS003G037082P07AtanP1 q11EdgeS003G037082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa8098081e8d2e36 : q11EdgeS003G037082P07AtanP2 = N3.frac (6703319624557654697775784448105103601) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanP2_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP2 = N3.frac (6703319624557654697775784448105103601) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_fa8098081e8d2e36
  have hBridge2 : q11EdgeS003G037082P07AtanP1 = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e0655bca12f5d693
  have hBridge3 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge10 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2589076983126931801 : Int) * (2589076983126931801 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (6703319624557654697775784448105103601 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07AtanP1 * (q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (6703319624557654697775784448105103601) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6703319624557654697775784448105103601 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (6703319624557654697775784448105103601 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P07AtanP1 * (q11EdgeS003G037082P07AtanDown ^ 2)) = q11EdgeS003G037082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07AtanDown ^ 2) 1 q11EdgeS003G037082P07AtanP1 q11EdgeS003G037082P07AtanP2 q11EdgeS003G037082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4bbfc1423e42aaa4 : q11EdgeS003G037082P07AtanP3 = N3.frac (17355410550485289767096851748483072712365287620366515401) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanP3_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP3 = N3.frac (17355410550485289767096851748483072712365287620366515401) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4bbfc1423e42aaa4
  have hBridge2 : q11EdgeS003G037082P07AtanP2 = N3.frac (6703319624557654697775784448105103601) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_fa8098081e8d2e36
  have hBridge3 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge10 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6703319624557654697775784448105103601 : Int) * (2589076983126931801 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (17355410550485289767096851748483072712365287620366515401 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07AtanP2 * (q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (17355410550485289767096851748483072712365287620366515401) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17355410550485289767096851748483072712365287620366515401 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (17355410550485289767096851748483072712365287620366515401 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P07AtanP2 * (q11EdgeS003G037082P07AtanDown ^ 2)) = q11EdgeS003G037082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07AtanDown ^ 2) 2 q11EdgeS003G037082P07AtanP2 q11EdgeS003G037082P07AtanP3 q11EdgeS003G037082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9db928adda07355 : q11EdgeS003G037082P07AtanP4 = N3.frac (44934493988979776734343388847905302658565301103460267976180241262943167201) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanP4_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP4 = N3.frac (44934493988979776734343388847905302658565301103460267976180241262943167201) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a9db928adda07355
  have hBridge2 : q11EdgeS003G037082P07AtanP3 = N3.frac (17355410550485289767096851748483072712365287620366515401) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4bbfc1423e42aaa4
  have hBridge3 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge10 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17355410550485289767096851748483072712365287620366515401 : Int) * (2589076983126931801 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (44934493988979776734343388847905302658565301103460267976180241262943167201 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07AtanP3 * (q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (44934493988979776734343388847905302658565301103460267976180241262943167201) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44934493988979776734343388847905302658565301103460267976180241262943167201 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (44934493988979776734343388847905302658565301103460267976180241262943167201 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P07AtanP3 * (q11EdgeS003G037082P07AtanDown ^ 2)) = q11EdgeS003G037082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07AtanDown ^ 2) 3 q11EdgeS003G037082P07AtanP3 q11EdgeS003G037082P07AtanP4 q11EdgeS003G037082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51308b8ea23a22c9 : q11EdgeS003G037082P07AtanP5 = N3.frac (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanP5_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP5 = N3.frac (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_51308b8ea23a22c9
  have hBridge2 : q11EdgeS003G037082P07AtanP4 = N3.frac (44934493988979776734343388847905302658565301103460267976180241262943167201) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a9db928adda07355
  have hBridge3 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge10 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44934493988979776734343388847905302658565301103460267976180241262943167201 : Int) * (2589076983126931801 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07AtanP4 * (q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P07AtanP4 * (q11EdgeS003G037082P07AtanDown ^ 2)) = q11EdgeS003G037082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07AtanDown ^ 2) 4 q11EdgeS003G037082P07AtanP4 q11EdgeS003G037082P07AtanP5 q11EdgeS003G037082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d08176493530441 : q11EdgeS003G037082P07AtanP6 = N3.frac (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanP6_exact : (q11EdgeS003G037082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P07AtanP6 = N3.frac (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0d08176493530441
  have hBridge2 : q11EdgeS003G037082P07AtanP5 = N3.frac (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_51308b8ea23a22c9
  have hBridge3 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1609060901 : Int) * (-1609060901 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2589076983126931801 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P07AtanDown ^ 2) = (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanDown) := pow_two q11EdgeS003G037082P07AtanDown
  have hBridge10 : (q11EdgeS003G037082P07AtanDown ^ 2) = N3.frac (2589076983126931801) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116338864135323011844412250897798611775848064033335263217309754059432188161349525356467059001 : Int) * (2589076983126931801 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P07AtanP5 * (q11EdgeS003G037082P07AtanDown ^ 2)) = N3.frac (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P07AtanP5 * (q11EdgeS003G037082P07AtanDown ^ 2)) = q11EdgeS003G037082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P07AtanDown ^ 2) 5 q11EdgeS003G037082P07AtanP5 q11EdgeS003G037082P07AtanP6 q11EdgeS003G037082P07AtanP5_exact hBridge19
def q11EdgeS003G037082P07AtanSeries : QI := ⟨((-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467 : Rat) / (6435 * 2 ^ 455)), ((-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397 : Rat) / (6435 * 2 ^ 455))⟩
def q11EdgeS003G037082P07AtanShifted : QI := ⟨((23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037 : Rat) / (613689422607421875 * 2 ^ 455)), ((4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719 : Rat) / (122737884521484375 * 2 ^ 455))⟩
def q11EdgeS003G037082P07AtanPositive : QI := ⟨((13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849 : Rat) / (122737884521484375 * 2 ^ 455)), ((65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843 : Rat) / (613689422607421875 * 2 ^ 455))⟩
def q11EdgeS003G037082P07AtanValue : QI := ⟨((317193811861 : Rat) / 274877906944), ((634387623723 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3f0cb493aa5fd276 : q11EdgeS003G037082P07AtanSeries.lo = N3.frac (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f573557362cf214 : q11EdgeS003G037082P07AtanSeries.hi = N3.frac (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanSeries_exact : atser q11EdgeS003G037082P07AtanRatio = q11EdgeS003G037082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P07AtanRatio q11EdgeS003G037082P07AtanDown q11EdgeS003G037082P07AtanUp q11EdgeS003G037082P07AtanH0 q11EdgeS003G037082P07AtanP6 q11EdgeS003G037082P07AtanSeries
    q11EdgeS003G037082P07AtanDown_exact q11EdgeS003G037082P07AtanUp_exact q11EdgeS003G037082P07AtanH0_exact q11EdgeS003G037082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P07AtanDown = N3.frac (-1609060901) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G037082P07AtanUp = N3.frac (-51489948831) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P07AtanH0 = N3.frac (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a45233d9a8d01ab2
  have hBridge7 : q11EdgeS003G037082P07AtanP6 = N3.frac (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0d08176493530441
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1609060901 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609060900 rfl
  have hBridge11 : q11EdgeS003G037082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-1609060901 : Int) * (1134453001524456463990355054467117249354813930757756070015838618278967549390182398517347025678913470414663931 : Int) * (((495 * 2 ^ 385 : Nat) : Int) : Int) = (-1825403968775096291483594759250763756119498572112426594757904371398550594371528890712663469268582645406455988427061831 : Int) * 34359738368 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanH0) = N3.frac (-1825403968775096291483594759250763756119498572112426594757904371398550594371528890712663469268582645406455988427061831) (((495 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G037082P07AtanDown) = N3.frac (1609060901) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1609060901) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1609060901 : Int) * (301210275375896108787594993572867049911122422621826677788297780413648873875505934999094706501183604779170190801 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) = N3.frac (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) / (13 : Rat)) = N3.frac (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-1825403968775096291483594759250763756119498572112426594757904371398550594371528890712663469268582645406455988427061831 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanH0) - (((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) / (13 : Rat))) = N3.frac (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-1825403968775096291483594759250763756119498572112426594757904371398550594371528890712663469268582645406455988427061831 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (484665677086797506488161617981446664483202615265179216427875113808686009695756941600490762627125048672399493242598971701 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (-28015736189482414990218108818647639996639624429363993894053113894351012792948579319225237331506306234291254505902031992853514645434059129477 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanH0) + (((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) / (13 : Rat))) = N3.frac (-28015736189482414990218108818647639996639624429363993894053113894351012792948579319225237331506306234291254505902031992853514645434059129477) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51489948831 : Int) * 34359738368 - (-1609060901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G037082P07AtanUp - q11EdgeS003G037082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-28015736189482414990218108818647639996639624429363993894053113894351012792948579319225237331506306234291254505902031992853514645434059129477 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 455 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanH0) + (((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P07AtanUp - q11EdgeS003G037082P07AtanDown)) = N3.frac (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G037082P07AtanSeries.lo = N3.frac (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3f0cb493aa5fd276
  have hBridge53 : q11EdgeS003G037082P07AtanSeries.hi = N3.frac (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8f573557362cf214
  have hInt54 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanH0) - (((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) / (13 : Rat))) = q11EdgeS003G037082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G037082P07AtanDown * q11EdgeS003G037082P07AtanH0) + (((-q11EdgeS003G037082P07AtanDown) * q11EdgeS003G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P07AtanUp - q11EdgeS003G037082P07AtanDown)) = q11EdgeS003G037082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_439dfd9761fd0238 : q11EdgeS003G037082P07AtanShifted.lo = N3.frac (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42728aa825b8a51f : q11EdgeS003G037082P07AtanShifted.hi = N3.frac (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanShifted_exact : atanS q11EdgeS003G037082P07AtanReduced = q11EdgeS003G037082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P07AtanReduced q11EdgeS003G037082P07AtanRatio q11EdgeS003G037082P07AtanIndex q11EdgeS003G037082P07AtanSeries q11EdgeS003G037082P07AtanShifted
    q11EdgeS003G037082P07AtanIndex_exact q11EdgeS003G037082P07AtanRatio_exact q11EdgeS003G037082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P07AtanSeries.lo = N3.frac (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3f0cb493aa5fd276
  have hBridge9 : q11EdgeS003G037082P07AtanSeries.hi = N3.frac (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8f573557362cf214
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (-28015736189482415470037129134577171419919626230996191732423703006878437056544941989824386930305678418777109506755830178529012955607041113467 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) = (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G037082P07AtanSeries.lo) = N3.frac (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (-28015736188937916409844956852662926395719191579278133524789094739650633273256956757099712402177014385436269820078768063332743405666009547397 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) = (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G037082P07AtanSeries.hi) = N3.frac (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P07AtanShifted.lo = N3.frac (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_439dfd9761fd0238
  have hBridge21 : q11EdgeS003G037082P07AtanShifted.hi = N3.frac (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_42728aa825b8a51f
  have hInt22 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) = (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G037082P07AtanSeries.lo) = q11EdgeS003G037082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) = (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G037082P07AtanSeries.hi) = q11EdgeS003G037082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_205be439fa27b9f9 : q11EdgeS003G037082P07AtanPositive.lo = N3.frac (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee470f4e4eeb9eef : q11EdgeS003G037082P07AtanPositive.hi = N3.frac (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P07AtanPositive_exact : atanP q11EdgeS003G037082P07AtanMagnitude = q11EdgeS003G037082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P07AtanMagnitude q11EdgeS003G037082P07AtanReduced q11EdgeS003G037082P07AtanShifted q11EdgeS003G037082P07AtanPositive
    q11EdgeS003G037082P07AtanReduced_exact q11EdgeS003G037082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P07AtanMagnitude = N3.frac (757142734816626244547) (335264311268750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (335264311268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335264311268749999999 rfl
  have hInt7 : (1 : Int) * 335264311268750000000 < (757142734816626244547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421878423547876244546 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P07AtanShifted.lo = N3.frac (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_439dfd9761fd0238
  have hBridge24 : q11EdgeS003G037082P07AtanShifted.hi = N3.frac (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_42728aa825b8a51f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) - (4760017069968993394265985113227941823041770648112569343119164048241604398057100907607551407925241328477258700368316552515905530799952105740675430212112719 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) = (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P07AtanShifted.hi) = N3.frac (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) - (23800085349793039494371569204527193617256573035236837939647198912549085115592526339033985877882860653652414724210874555556158968874630743975298902019058037 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) = (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P07AtanShifted.lo) = N3.frac (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P07AtanPositive.lo = N3.frac (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_205be439fa27b9f9
  have hBridge46 : q11EdgeS003G037082P07AtanPositive.hi = N3.frac (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ee470f4e4eeb9eef
  have hInt47 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) = (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P07AtanShifted.hi) = q11EdgeS003G037082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) = (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P07AtanShifted.lo) = q11EdgeS003G037082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P07AtanValue_exact : atanI q11EdgeS003G037082P07AtanArgument = q11EdgeS003G037082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P07AtanArgument q11EdgeS003G037082P07AtanMagnitude q11EdgeS003G037082P07AtanPositive q11EdgeS003G037082P07AtanValue
    q11EdgeS003G037082P07AtanMagnitude_exact q11EdgeS003G037082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P07AtanArgument = N3.frac (757142734816626244547) (335264311268750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (335264311268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335264311268749999999 rfl
  have hInt7 : (0 : Int) * 335264311268750000000 ≤ (757142734816626244547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757142734816626244547 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P07AtanPositive.lo = N3.frac (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_205be439fa27b9f9
  have hBridge10 : q11EdgeS003G037082P07AtanPositive.hi = N3.frac (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843) (((613689422607421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ee470f4e4eeb9eef
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1268775247444 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) ≤ (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9742214925585887320188362373840084520087196118086376375841578106130339450234095974568399386989509725858531327760227758309244881144293052595748996145741824 rfl
  have hInt13 : (13176847859312384653176157273663274847667056593212348158620027655783736804028256572676585042653647737250438950373338787261401718852584971452441135127260849 : Int) * 1099511627776 < ((1268775247444 : Int)+1) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1676747942681276597499378602134791404145426333141386607340524998672916943832592591359431207109778712577764635463216711911202290438068547404251003854258175 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P07AtanPositive.lo) = N3.frac (1268775247444) 1099511627776 := root129_rdn_cert (1268775247444 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1268775247446 : Int)-1) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) < (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48711125317258814804618183706561380272496050725139061455883958413983812529586627705879391309532221214574338418341138558457917933880184078532872154715783167 rfl
  have hInt17 : (65884239296613850743124616801635568834229756695787121467154575168858314969413813640006777784863251889134269294349884354291284678468640753745795103967368843 : Int) * 1099511627776 ≤ (1268775247446 : Int) * ((613689422607421875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8383689024077004783820521173312999348667061530999753460026557110032469440746815123759761660964220977607141397776083792644317924031623921467127845284216832 rfl
  have hBridge18 : (rup q11EdgeS003G037082P07AtanPositive.hi) = N3.frac (1268775247446) 1099511627776 := root129_rup_cert (1268775247446 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P07AtanValue.lo = N3.frac (317193811861) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G037082P07AtanValue.hi = N3.frac (634387623723) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268775247444 : Int) * 274877906944 = (317193811861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P07AtanPositive.lo) = q11EdgeS003G037082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1268775247446 : Int) * 549755813888 = (634387623723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P07AtanPositive.hi) = q11EdgeS003G037082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P07 : EV := ⟨⟨((-329724142587 : Rat) / 1099511627776), ((-329724142581 : Rat) / 1099511627776)⟩, ⟨((125291361773 : Rat) / 549755813888), ((250582723549 : Rat) / 1099511627776)⟩, ⟨((317193811861 : Rat) / 274877906944), ((634387623723 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082P07AtU_exact : edge q11EdgeS003G037082P07U q11EdgeS003G037082Y = q11EdgeS003G037082P07 := by
  refine q11Edge082_exact q11EdgeS003G037082P07U q11EdgeS003G037082Y q11EdgeS003G037082P07LogArgument q11EdgeS003G037082P07AtanArgument q11EdgeS003G037082P07LogValue q11EdgeS003G037082P07AtanValue q11EdgeS003G037082P07
    q11EdgeS003G037082P07LogArgument_exact q11EdgeS003G037082P07AtanArgument_exact q11EdgeS003G037082P07LogValue_exact q11EdgeS003G037082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P07U = N3.frac (757142734816626244547) (659294436310675780625) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (659294436310675780625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659294436310675780624 rfl
  have hInt18 : (0 : Int) * 659294436310675780625 ≤ (757142734816626244547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757142734816626244547 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P07LogValue.lo = N3.frac (125291361773) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G037082P07LogValue.hi = N3.frac (250582723549) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (125291361773 : Int) * (549755813888 : Int) = (125291361773 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) = N3.frac (125291361773) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (250582723549 : Int) * (1099511627776 : Int) = (250582723549 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) = N3.frac (250582723549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P07AtanValue.lo = N3.frac (317193811861) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G037082P07AtanValue.hi = N3.frac (634387623723) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((125291361773 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-424464452115 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) - (1 : Rat)) = N3.frac (-424464452115) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (72490189885161148760157323264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (757142734816626244547 : Int) * (-424464452115 : Int) * (72490189885161148760157323264000 : Int) = (-64276035221358398776874472273381 : Int) * 659294436310675780625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) - (1 : Rat))) = N3.frac (-64276035221358398776874472273381) (72490189885161148760157323264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (317193811861 : Int) * (2265318433911285898754916352 : Int) = (1329297060903595371358046875 : Int) * 1054871098097081249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.lo) = N3.frac (1329297060903595371358046875) (2265318433911285898754916352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (72490189885161148760157323264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (72490189885161148760157323264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-64276035221358398776874472273381 : Int) * 2265318433911285898754916352 + (1329297060903595371358046875 : Int) * 72490189885161148760157323264000) * (72490189885161148760157323264000 : Int) = (-21738529272443346893416972273381 : Int) * 72490189885161148760157323264000 * 2265318433911285898754916352 := rfl
  have hBridge57 : ((q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.lo)) = N3.frac (-21738529272443346893416972273381) (72490189885161148760157323264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((250582723549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-848928904227 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) - (1 : Rat)) = N3.frac (-848928904227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (659294436310675780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (757142734816626244547 : Int) * (-848928904227 : Int) * (724901898851611487601573232640000 : Int) = (-642760352211312559564294844000169 : Int) * 659294436310675780625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) - (1 : Rat))) = N3.frac (-642760352211312559564294844000169) (724901898851611487601573232640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (634387623723 : Int) * (4530636867822571797509832704 : Int) = (2658594121811381546606953125 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.hi) = N3.frac (2658594121811381546606953125) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-642760352211312559564294844000169 : Int) * 4530636867822571797509832704 + (2658594121811381546606953125 : Int) * 724901898851611487601573232640000) * (724901898851611487601573232640000 : Int) = (-217385292721491512107182344000169 : Int) * 724901898851611487601573232640000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.hi)) = N3.frac (-217385292721491512107182344000169) (724901898851611487601573232640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (72490189885161148760157323264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-329724142587 : Int) * 72490189885161148760157323264000 ≤ (-21738529272443346893416972273381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53170445744503557440785658937344 rfl
  have hInt80 : (-21738529272443346893416972273381 : Int) * 1099511627776 < ((-329724142587 : Int)+1) * 72490189885161148760157323264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19319744140657591319371664326655 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.lo))) = N3.frac (-329724142587) 1099511627776 := root129_rdn_cert (-329724142587 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (724901898851611487601573232640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-329724142581 : Int)-1) * 724901898851611487601573232640000 < (-217385292721491512107182344000169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141910702874586934033011867385855 rfl
  have hInt84 : (-217385292721491512107182344000169 : Int) * 1099511627776 ≤ (-329724142581 : Int) * 724901898851611487601573232640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582991195977024553568561365254144 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.hi))) = N3.frac (-329724142581) 1099511627776 := root129_rup_cert (-329724142581 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P07.g.lo = N3.frac (-329724142587) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-329724142587 : Int) * 1099511627776 = (-329724142587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.lo))) = q11EdgeS003G037082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P07.g.hi = N3.frac (-329724142581) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-329724142581 : Int) * 1099511627776 = (-329724142581 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P07AtanValue.hi))) = q11EdgeS003G037082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P07.l.lo = N3.frac (125291361773) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (125291361773 : Int) * 549755813888 = (125291361773 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.lo) = q11EdgeS003G037082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P07.l.hi = N3.frac (250582723549) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250582723549 : Int) * 1099511627776 = (250582723549 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P07LogValue.hi) = q11EdgeS003G037082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P07.a.lo = N3.frac (317193811861) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (317193811861 : Int) * 274877906944 = (317193811861 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G037082P07AtanValue.lo = q11EdgeS003G037082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P07.a.hi = N3.frac (634387623723) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (634387623723 : Int) * 549755813888 = (634387623723 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082P07AtanValue.hi = q11EdgeS003G037082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P07_exact : edge (q11EdgeS003G037082X - pinnedEdge 7) q11EdgeS003G037082Y = q11EdgeS003G037082P07 := by
  rw [q11EdgeS003G037082P07U_exact]
  exact q11EdgeS003G037082P07AtU_exact

end Li2Lean.P0.Q11Data
end
