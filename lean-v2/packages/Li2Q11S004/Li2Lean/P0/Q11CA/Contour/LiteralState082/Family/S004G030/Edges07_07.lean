/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082P07U : Rat := ((592702750305215606003 : Rat) / 788246745369184750625)
def q11EdgeS004G030082P07LogArgument : Rat := ((886347961088455352355297345147778529636009 : Rat) / 621332931585112381103883311344043437890625)
def q11EdgeS004G030082P07AtanArgument : Rat := ((592702750305215606003 : Rat) / 731472084818750000000)
theorem q11EdgeS004G030082P07U_exact : q11EdgeS004G030082X - pinnedEdge 7 = q11EdgeS004G030082P07U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (36 : Int) * 6305973962953478005000) * (788246745369184750625 : Int) = (592702750305215606003 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 7) = N3.frac (592702750305215606003) (788246745369184750625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P07U = N3.frac (592702750305215606003) (788246745369184750625) := rfl
  have hInt9 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (592702750305215606003 : Int) * 788246745369184750625 = (592702750305215606003 : Int) * 788246745369184750625 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 7) = q11EdgeS004G030082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P07LogArgument_exact : q11EdgeS004G030082P07U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P07LogArgument := by
  have hBridge1 : q11EdgeS004G030082P07U = N3.frac (592702750305215606003) (788246745369184750625) := rfl
  have hInt2 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592702750305215606003 : Int) * (592702750305215606003 : Int) * (621332931585112381103883311344043437890625 : Int) = (351296550219366758134945782647778529636009 : Int) * 788246745369184750625 * 788246745369184750625 := rfl
  have hBridge6 : (q11EdgeS004G030082P07U * q11EdgeS004G030082P07U) = N3.frac (351296550219366758134945782647778529636009) (621332931585112381103883311344043437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07U ^ 2) = (q11EdgeS004G030082P07U * q11EdgeS004G030082P07U) := pow_two q11EdgeS004G030082P07U
  have hBridge8 : (q11EdgeS004G030082P07U ^ 2) = N3.frac (351296550219366758134945782647778529636009) (621332931585112381103883311344043437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((351296550219366758134945782647778529636009 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 621332931585112381103883311344043437890625) * (621332931585112381103883311344043437890625 : Int) = (886347961088455352355297345147778529636009 : Int) * 621332931585112381103883311344043437890625 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P07U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (886347961088455352355297345147778529636009) (621332931585112381103883311344043437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P07LogArgument = N3.frac (886347961088455352355297345147778529636009) (621332931585112381103883311344043437890625) := rfl
  have hInt23 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (886347961088455352355297345147778529636009 : Int) * 621332931585112381103883311344043437890625 = (886347961088455352355297345147778529636009 : Int) * 621332931585112381103883311344043437890625 := rfl
  have hBridge26 : ((q11EdgeS004G030082P07U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P07AtanArgument_exact : q11EdgeS004G030082P07U / q11EdgeS004G030082Y = q11EdgeS004G030082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P07U = N3.frac (592702750305215606003) (788246745369184750625) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (592702750305215606003 : Int) * 1261194792590695601 * (731472084818750000000 : Int) = (592702750305215606003 : Int) * 788246745369184750625 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P07U / q11EdgeS004G030082Y) = N3.frac (592702750305215606003) (731472084818750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P07AtanArgument = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hInt10 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (592702750305215606003 : Int) * 731472084818750000000 = (592702750305215606003 : Int) * 731472084818750000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P07U / q11EdgeS004G030082Y) = q11EdgeS004G030082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P07LogK : Int := 1
def q11EdgeS004G030082P07LogDown : Rat := ((784241297967 : Rat) / 1099511627776)
def q11EdgeS004G030082P07LogUp : Rat := ((49015081123 : Rat) / 68719476736)
def q11EdgeS004G030082P07LogY : Rat := ((-315270329809 : Rat) / 1883752925743)
theorem q11EdgeS004G030082P07LogK_exact : logRed q11EdgeS004G030082P07LogArgument = q11EdgeS004G030082P07LogK := by
  have hBridge1 : q11EdgeS004G030082P07LogArgument = N3.frac (886347961088455352355297345147778529636009) (621332931585112381103883311344043437890625) := rfl
  have hInt2 : (621332931585112381103883311344043437890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-68339242542245259136815608966102537626486 : Int) * 886347961088455352355297345147778529636009 + (97487748050178955002959435657574289198887 : Int) * 621332931585112381103883311344043437890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P07LogArgument.num = (886347961088455352355297345147778529636009 : Int) ∧ q11EdgeS004G030082P07LogArgument.den = (621332931585112381103883311344043437890625 : Nat) := N3.canonical hInt2 (-68339242542245259136815608966102537626486) (97487748050178955002959435657574289198887) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 886347961088455352355297345147778529636009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (886347961088455352355297345147778529636009 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 886347961088455352355297345147778529636009 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 621332931585112381103883311344043437890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (621332931585112381103883311344043437890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 621332931585112381103883311344043437890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1242665863170224762207766622688086875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (886347961088455352355297345147778529636009 : Int) * 1 * (1242665863170224762207766622688086875781250 : Int) = (886347961088455352355297345147778529636009 : Int) * 621332931585112381103883311344043437890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P07LogArgument / pow2z (1 : Int)) = N3.frac (886347961088455352355297345147778529636009) (1242665863170224762207766622688086875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1242665863170224762207766622688086875781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1242665863170224762207766622688086875781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (886347961088455352355297345147778529636009 : Int) * 3 ≤ (4 : Int) * 1242665863170224762207766622688086875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311619569415532991765174455309011914216973 rfl
  have hBridge42 : (q11EdgeS004G030082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1242665863170224762207766622688086875781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1242665863170224762207766622688086875781249 rfl
  have hInt45 : (2 : Int) * 1242665863170224762207766622688086875781250 ≤ (886347961088455352355297345147778529636009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173712156924916532650358790067161837345527 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 886347961088455352355297345147778529636009 : Int) - (Nat.log2 621332931585112381103883311344043437890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G030082P07LogDown_exact : rdn (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK) = q11EdgeS004G030082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogArgument = N3.frac (886347961088455352355297345147778529636009) (621332931585112381103883311344043437890625) := rfl
  have hInt10 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242665863170224762207766622688086875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886347961088455352355297345147778529636009 : Int) * 1 * (1242665863170224762207766622688086875781250 : Int) = (886347961088455352355297345147778529636009 : Int) * 621332931585112381103883311344043437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK) = N3.frac (886347961088455352355297345147778529636009) (1242665863170224762207766622688086875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1242665863170224762207766622688086875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (784241297967 : Int) * 1242665863170224762207766622688086875781250 ≤ (886347961088455352355297345147778529636009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406764208729794754800064339686715212467234 rfl
  have hInt18 : (886347961088455352355297345147778529636009 : Int) * 1099511627776 < ((784241297967 : Int)+1) * 1242665863170224762207766622688086875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835901654440430007407702283001371663314015 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK)) = N3.frac (784241297967) 1099511627776 := root129_rdn_cert (784241297967 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P07LogDown = N3.frac (784241297967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (784241297967 : Int) * 1099511627776 = (784241297967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK)) = q11EdgeS004G030082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P07LogUp_exact : rup (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK) = q11EdgeS004G030082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogArgument = N3.frac (886347961088455352355297345147778529636009) (621332931585112381103883311344043437890625) := rfl
  have hInt10 : (621332931585112381103883311344043437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1242665863170224762207766622688086875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886347961088455352355297345147778529636009 : Int) * 1 * (1242665863170224762207766622688086875781250 : Int) = (886347961088455352355297345147778529636009 : Int) * 621332931585112381103883311344043437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK) = N3.frac (886347961088455352355297345147778529636009) (1242665863170224762207766622688086875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1242665863170224762207766622688086875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((784241297968 : Int)-1) * 1242665863170224762207766622688086875781250 < (886347961088455352355297345147778529636009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406764208729794754800064339686715212467233 rfl
  have hInt18 : (886347961088455352355297345147778529636009 : Int) * 1099511627776 ≤ (784241297968 : Int) * 1242665863170224762207766622688086875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 835901654440430007407702283001371663314016 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK)) = N3.frac (784241297968) 1099511627776 := root129_rup_cert (784241297968 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P07LogUp = N3.frac (49015081123) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (784241297968 : Int) * 68719476736 = (49015081123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P07LogArgument / pow2z q11EdgeS004G030082P07LogK)) = q11EdgeS004G030082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P07LogY_exact : logCoordinate q11EdgeS004G030082P07LogDown = q11EdgeS004G030082P07LogY := by
  have hBridge1 : q11EdgeS004G030082P07LogDown = N3.frac (784241297967) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((784241297967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-315270329809 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P07LogDown - (1 : Rat)) = N3.frac (-315270329809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((784241297967 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1883752925743 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P07LogDown + (1 : Rat)) = N3.frac (1883752925743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-315270329809 : Int) * 1099511627776 * (1883752925743 : Int) = (-315270329809 : Int) * 1099511627776 * (1883752925743 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P07LogDown - (1 : Rat)) / (q11EdgeS004G030082P07LogDown + (1 : Rat))) = N3.frac (-315270329809) (1883752925743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P07LogDown = ((q11EdgeS004G030082P07LogDown - (1 : Rat)) / (q11EdgeS004G030082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P07LogDown = N3.frac (-315270329809) (1883752925743) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt23 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-315270329809 : Int) * 1883752925743 = (-315270329809 : Int) * 1883752925743 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P07LogDown = q11EdgeS004G030082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P07LogH0 : Rat := ((1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892 : Rat) / 1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785)
def q11EdgeS004G030082P07LogH1 : Rat := ((186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547 : Rat) / 549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465)
def q11EdgeS004G030082P07LogH2 : Rat := ((31598756092562071784905212477865358847122175382233230096473450490137513352032 : Rat) / 154827063900888664663844627661339092654098996589815983906904740856438023943785)
def q11EdgeS004G030082P07LogH3 : Rat := ((1274391841789810162377453791688924471324427120910255 : Rat) / 8726276984466369737798335707984633958262024308891893)
def q11EdgeS004G030082P07LogH4 : Rat := ((39928334365419317898910868 : Rat) / 351303983439285934738102851)
def q11EdgeS004G030082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P07LogP1 : Rat := ((99395380857875633976481 : Rat) / 3548525085245312472102049)
def q11EdgeS004G030082P07LogP2 : Rat := ((9879441735882149999617083486109201928461143361 : Rat) / 12592030280615252146895145321767148568920669998401)
def q11EdgeS004G030082P07LogP3 : Rat := ((981970874001198276932545257611941814211995770703895865027288243292641 : Rat) / 44683135324931793553779113322175784315757286173107066062598770809938823649)
def q11EdgeS004G030082P07LogP4 : Rat := ((97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321 : Rat) / 158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801)
def q11EdgeS004G030082P07LogP5 : Rat := ((9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401 : Rat) / 562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249)
def q11EdgeS004G030082P07LogP6 : Rat := ((964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881 : Rat) / 1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201)
theorem q11EdgeS004G030082P07LogH6_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 6 0 = q11EdgeS004G030082P07LogH6 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P07LogH5_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 5 1 = q11EdgeS004G030082P07LogH5 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99395380857875633976481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3548525085245312472102049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH6)) = q11EdgeS004G030082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 5 0 q11EdgeS004G030082P07LogH6 q11EdgeS004G030082P07LogH5 q11EdgeS004G030082P07LogH6_exact hBridge32
theorem q11EdgeS004G030082P07LogH4_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 4 2 = q11EdgeS004G030082P07LogH4 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH4 = N3.frac (39928334365419317898910868) (351303983439285934738102851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39033775937698437193122539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99395380857875633976481 : Int) * (1 : Int) * (39033775937698437193122539 : Int) = (99395380857875633976481 : Int) * 3548525085245312472102049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH5) = N3.frac (99395380857875633976481) (39033775937698437193122539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39033775937698437193122539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351303983439285934738102851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39033775937698437193122539 + (99395380857875633976481 : Int) * 9) * (351303983439285934738102851 : Int) = (39928334365419317898910868 : Int) * 9 * 39033775937698437193122539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH5)) = N3.frac (39928334365419317898910868) (351303983439285934738102851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351303983439285934738102851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351303983439285934738102851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39928334365419317898910868 : Int) * 351303983439285934738102851 = (39928334365419317898910868 : Int) * 351303983439285934738102851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH5)) = q11EdgeS004G030082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 4 1 q11EdgeS004G030082P07LogH5 q11EdgeS004G030082P07LogH4 q11EdgeS004G030082P07LogH5_exact hBridge32
theorem q11EdgeS004G030082P07LogH3_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 3 3 = q11EdgeS004G030082P07LogH3 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH3 = N3.frac (1274391841789810162377453791688924471324427120910255) (8726276984466369737798335707984633958262024308891893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P07LogH4 = N3.frac (39928334365419317898910868) (351303983439285934738102851) := rfl
  have hInt19 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351303983439285934738102851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1246610997780909962542619386854947708323146329841699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99395380857875633976481 : Int) * (39928334365419317898910868 : Int) * (1246610997780909962542619386854947708323146329841699 : Int) = (3968692001271457119262057833425251857325827295508 : Int) * 3548525085245312472102049 * 351303983439285934738102851 := rfl
  have hBridge23 : ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH4) = N3.frac (3968692001271457119262057833425251857325827295508) (1246610997780909962542619386854947708323146329841699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1246610997780909962542619386854947708323146329841699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8726276984466369737798335707984633958262024308891893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1246610997780909962542619386854947708323146329841699 + (3968692001271457119262057833425251857325827295508 : Int) * 7) * (8726276984466369737798335707984633958262024308891893 : Int) = (1274391841789810162377453791688924471324427120910255 : Int) * 7 * 1246610997780909962542619386854947708323146329841699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH4)) = N3.frac (1274391841789810162377453791688924471324427120910255) (8726276984466369737798335707984633958262024308891893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8726276984466369737798335707984633958262024308891893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8726276984466369737798335707984633958262024308891893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1274391841789810162377453791688924471324427120910255 : Int) * 8726276984466369737798335707984633958262024308891893 = (1274391841789810162377453791688924471324427120910255 : Int) * 8726276984466369737798335707984633958262024308891893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH4)) = q11EdgeS004G030082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 3 2 q11EdgeS004G030082P07LogH4 q11EdgeS004G030082P07LogH3 q11EdgeS004G030082P07LogH4_exact hBridge32
theorem q11EdgeS004G030082P07LogH2_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 2 4 = q11EdgeS004G030082P07LogH2 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH2 = N3.frac (31598756092562071784905212477865358847122175382233230096473450490137513352032) (154827063900888664663844627661339092654098996589815983906904740856438023943785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P07LogH3 = N3.frac (1274391841789810162377453791688924471324427120910255) (8726276984466369737798335707984633958262024308891893) := rfl
  have hInt19 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8726276984466369737798335707984633958262024308891893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30965412780177732932768925532267818530819799317963196781380948171287604788757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99395380857875633976481 : Int) * (1274391841789810162377453791688924471324427120910255 : Int) * (30965412780177732932768925532267818530819799317963196781380948171287604788757 : Int) = (126668662476867770427257389119508063260475212854006663018500463769981712655 : Int) * 3548525085245312472102049 * 8726276984466369737798335707984633958262024308891893 := rfl
  have hBridge23 : ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH3) = N3.frac (126668662476867770427257389119508063260475212854006663018500463769981712655) (30965412780177732932768925532267818530819799317963196781380948171287604788757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30965412780177732932768925532267818530819799317963196781380948171287604788757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154827063900888664663844627661339092654098996589815983906904740856438023943785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30965412780177732932768925532267818530819799317963196781380948171287604788757 + (126668662476867770427257389119508063260475212854006663018500463769981712655 : Int) * 5) * (154827063900888664663844627661339092654098996589815983906904740856438023943785 : Int) = (31598756092562071784905212477865358847122175382233230096473450490137513352032 : Int) * 5 * 30965412780177732932768925532267818530819799317963196781380948171287604788757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH3)) = N3.frac (31598756092562071784905212477865358847122175382233230096473450490137513352032) (154827063900888664663844627661339092654098996589815983906904740856438023943785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154827063900888664663844627661339092654098996589815983906904740856438023943785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154827063900888664663844627661339092654098996589815983906904740856438023943785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31598756092562071784905212477865358847122175382233230096473450490137513352032 : Int) * 154827063900888664663844627661339092654098996589815983906904740856438023943785 = (31598756092562071784905212477865358847122175382233230096473450490137513352032 : Int) * 154827063900888664663844627661339092654098996589815983906904740856438023943785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH3)) = q11EdgeS004G030082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 2 3 q11EdgeS004G030082P07LogH3 q11EdgeS004G030082P07LogH2 q11EdgeS004G030082P07LogH3_exact hBridge32
theorem q11EdgeS004G030082P07LogH1_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 1 5 = q11EdgeS004G030082P07LogH1 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH1 = N3.frac (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547) (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P07LogH2 = N3.frac (31598756092562071784905212477865358847122175382233230096473450490137513352032) (154827063900888664663844627661339092654098996589815983906904740856438023943785) := rfl
  have hInt19 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154827063900888664663844627661339092654098996589815983906904740856438023943785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99395380857875633976481 : Int) * (31598756092562071784905212477865358847122175382233230096473450490137513352032 : Int) * (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) = (3140770396455325214422810730506272349490340523889247060833473433443703556635665344140373011761559392 : Int) * 3548525085245312472102049 * 154827063900888664663844627661339092654098996589815983906904740856438023943785 := rfl
  have hBridge23 : ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH2) = N3.frac (3140770396455325214422810730506272349490340523889247060833473433443703556635665344140373011761559392) (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 + (3140770396455325214422810730506272349490340523889247060833473433443703556635665344140373011761559392 : Int) * 3) * (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) = (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547 : Int) * 3 * 549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH2)) = N3.frac (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547) (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547 : Int) * 549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 = (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547 : Int) * 549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH2)) = q11EdgeS004G030082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 1 4 q11EdgeS004G030082P07LogH2 q11EdgeS004G030082P07LogH1 q11EdgeS004G030082P07LogH2_exact hBridge32
theorem q11EdgeS004G030082P07LogH0_exact : hsum (q11EdgeS004G030082P07LogY ^ 2) 0 6 = q11EdgeS004G030082P07LogH0 := by
  have hBridge1 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt2 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge6 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge8 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P07LogH0 = N3.frac (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892) (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P07LogH1 = N3.frac (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547) (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465) := rfl
  have hInt19 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99395380857875633976481 : Int) * (186276677105516121929634364786584677999494630367128424820844558491711657857328876349083283442414664547 : Int) * (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) = (18515041265842297502249227777782953379752943301386891957795112803214775691324968508070670472737422959330685955872797302519107 : Int) * 3548525085245312472102049 * 549407720127182390145634662168235216950012869529717533280033255174803862902079633014828731291959315465 := rfl
  have hBridge23 : ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH1) = N3.frac (18515041265842297502249227777782953379752943301386891957795112803214775691324968508070670472737422959330685955872797302519107) (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 + (18515041265842297502249227777782953379752943301386891957795112803214775691324968508070670472737422959330685955872797302519107 : Int) * 1) * (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) = (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892 : Int) * 1 * 1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH1)) = N3.frac (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892) (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892 : Int) * 1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 = (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892 : Int) * 1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P07LogY ^ 2) * q11EdgeS004G030082P07LogH1)) = q11EdgeS004G030082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 0 5 q11EdgeS004G030082P07LogH1 q11EdgeS004G030082P07LogH0 q11EdgeS004G030082P07LogH1_exact hBridge32
theorem q11EdgeS004G030082P07LogP0_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P07LogP0 := by
  have hBridge1 : q11EdgeS004G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P07LogP1_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P07LogP1 := by
  have hBridge1 : q11EdgeS004G030082P07LogP1 = N3.frac (99395380857875633976481) (3548525085245312472102049) := rfl
  have hBridge2 : q11EdgeS004G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt4 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge8 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge10 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99395380857875633976481 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1 * 3548525085245312472102049 := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogP0 * (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99395380857875633976481 : Int) * 3548525085245312472102049 = (99395380857875633976481 : Int) * 3548525085245312472102049 := rfl
  have hBridge19 : (q11EdgeS004G030082P07LogP0 * (q11EdgeS004G030082P07LogY ^ 2)) = q11EdgeS004G030082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 0 q11EdgeS004G030082P07LogP0 q11EdgeS004G030082P07LogP1 q11EdgeS004G030082P07LogP0_exact hBridge19
theorem q11EdgeS004G030082P07LogP2_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P07LogP2 := by
  have hBridge1 : q11EdgeS004G030082P07LogP2 = N3.frac (9879441735882149999617083486109201928461143361) (12592030280615252146895145321767148568920669998401) := rfl
  have hBridge2 : q11EdgeS004G030082P07LogP1 = N3.frac (99395380857875633976481) (3548525085245312472102049) := rfl
  have hBridge3 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt4 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge8 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge10 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge9.trans hBridge8
  have hInt11 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12592030280615252146895145321767148568920669998401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99395380857875633976481 : Int) * (99395380857875633976481 : Int) * (12592030280615252146895145321767148568920669998401 : Int) = (9879441735882149999617083486109201928461143361 : Int) * 3548525085245312472102049 * 3548525085245312472102049 := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogP1 * (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (9879441735882149999617083486109201928461143361) (12592030280615252146895145321767148568920669998401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12592030280615252146895145321767148568920669998401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12592030280615252146895145321767148568920669998401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9879441735882149999617083486109201928461143361 : Int) * 12592030280615252146895145321767148568920669998401 = (9879441735882149999617083486109201928461143361 : Int) * 12592030280615252146895145321767148568920669998401 := rfl
  have hBridge19 : (q11EdgeS004G030082P07LogP1 * (q11EdgeS004G030082P07LogY ^ 2)) = q11EdgeS004G030082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 1 q11EdgeS004G030082P07LogP1 q11EdgeS004G030082P07LogP2 q11EdgeS004G030082P07LogP1_exact hBridge19
theorem q11EdgeS004G030082P07LogP3_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P07LogP3 := by
  have hBridge1 : q11EdgeS004G030082P07LogP3 = N3.frac (981970874001198276932545257611941814211995770703895865027288243292641) (44683135324931793553779113322175784315757286173107066062598770809938823649) := rfl
  have hBridge2 : q11EdgeS004G030082P07LogP2 = N3.frac (9879441735882149999617083486109201928461143361) (12592030280615252146895145321767148568920669998401) := rfl
  have hBridge3 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt4 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge8 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge10 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge9.trans hBridge8
  have hInt11 : (12592030280615252146895145321767148568920669998401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44683135324931793553779113322175784315757286173107066062598770809938823649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9879441735882149999617083486109201928461143361 : Int) * (99395380857875633976481 : Int) * (44683135324931793553779113322175784315757286173107066062598770809938823649 : Int) = (981970874001198276932545257611941814211995770703895865027288243292641 : Int) * 12592030280615252146895145321767148568920669998401 * 3548525085245312472102049 := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogP2 * (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (981970874001198276932545257611941814211995770703895865027288243292641) (44683135324931793553779113322175784315757286173107066062598770809938823649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44683135324931793553779113322175784315757286173107066062598770809938823649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44683135324931793553779113322175784315757286173107066062598770809938823649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (981970874001198276932545257611941814211995770703895865027288243292641 : Int) * 44683135324931793553779113322175784315757286173107066062598770809938823649 = (981970874001198276932545257611941814211995770703895865027288243292641 : Int) * 44683135324931793553779113322175784315757286173107066062598770809938823649 := rfl
  have hBridge19 : (q11EdgeS004G030082P07LogP2 * (q11EdgeS004G030082P07LogY ^ 2)) = q11EdgeS004G030082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 2 q11EdgeS004G030082P07LogP2 q11EdgeS004G030082P07LogP3 q11EdgeS004G030082P07LogP2_exact hBridge19
theorem q11EdgeS004G030082P07LogP4_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P07LogP4 := by
  have hBridge1 : q11EdgeS004G030082P07LogP4 = N3.frac (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321) (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801) := rfl
  have hBridge2 : q11EdgeS004G030082P07LogP3 = N3.frac (981970874001198276932545257611941814211995770703895865027288243292641) (44683135324931793553779113322175784315757286173107066062598770809938823649) := rfl
  have hBridge3 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt4 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge8 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge10 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge9.trans hBridge8
  have hInt11 : (44683135324931793553779113322175784315757286173107066062598770809938823649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981970874001198276932545257611941814211995770703895865027288243292641 : Int) * (99395380857875633976481 : Int) * (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 : Int) = (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321 : Int) * 44683135324931793553779113322175784315757286173107066062598770809938823649 * 3548525085245312472102049 := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogP3 * (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321) (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321 : Int) * 158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 = (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321 : Int) * 158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 := rfl
  have hBridge19 : (q11EdgeS004G030082P07LogP3 * (q11EdgeS004G030082P07LogY ^ 2)) = q11EdgeS004G030082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 3 q11EdgeS004G030082P07LogP3 q11EdgeS004G030082P07LogP4 q11EdgeS004G030082P07LogP3_exact hBridge19
theorem q11EdgeS004G030082P07LogP5_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P07LogP5 := by
  have hBridge1 : q11EdgeS004G030082P07LogP5 = N3.frac (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401) (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249) := rfl
  have hBridge2 : q11EdgeS004G030082P07LogP4 = N3.frac (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321) (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801) := rfl
  have hBridge3 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt4 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge8 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge10 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge9.trans hBridge8
  have hInt11 : (158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97603369012690109271272685845117504993852098111957419654287388260682905564423853215394376321 : Int) * (99395380857875633976481 : Int) * (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 : Int) = (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401 : Int) * 158559226587931425727455890957643641255414969561246041350658948102396497230037412125491697342556801 * 3548525085245312472102049 := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogP4 * (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401) (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401 : Int) * 562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 = (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401 : Int) * 562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 := rfl
  have hBridge19 : (q11EdgeS004G030082P07LogP4 * (q11EdgeS004G030082P07LogY ^ 2)) = q11EdgeS004G030082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 4 q11EdgeS004G030082P07LogP4 q11EdgeS004G030082P07LogP5 q11EdgeS004G030082P07LogP4_exact hBridge19
theorem q11EdgeS004G030082P07LogP6_exact : (q11EdgeS004G030082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P07LogP6 := by
  have hBridge1 : q11EdgeS004G030082P07LogP6 = N3.frac (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881) (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201) := rfl
  have hBridge2 : q11EdgeS004G030082P07LogP5 = N3.frac (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401) (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249) := rfl
  have hBridge3 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hInt4 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge8 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge10 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge9.trans hBridge8
  have hInt11 : (562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9701324036028110303261619594008950229827770058343006440432630456808843927568343170947585550198501522639602177306401 : Int) * (99395380857875633976481 : Int) * (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 : Int) = (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881 : Int) * 562651393044370178302565996219981550431424066720376627105108422653767081698632761270333546346105876746425826875832650985249 * 3548525085245312472102049 := rfl
  have hBridge15 : (q11EdgeS004G030082P07LogP5 * (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881) (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881 : Int) * 1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 = (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881 : Int) * 1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 := rfl
  have hBridge19 : (q11EdgeS004G030082P07LogP5 * (q11EdgeS004G030082P07LogY ^ 2)) = q11EdgeS004G030082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07LogY ^ 2) 5 q11EdgeS004G030082P07LogP5 q11EdgeS004G030082P07LogP6 q11EdgeS004G030082P07LogP5_exact hBridge19
def q11EdgeS004G030082P07LogPositive : QI := ⟨((390593309975 : Rat) / 1099511627776), ((390593310343 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082P07LogPositive_exact : logPos q11EdgeS004G030082P07LogArgument q11EdgeS004G030082P07LogK = q11EdgeS004G030082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P07LogArgument q11EdgeS004G030082P07LogK q11EdgeS004G030082P07LogDown q11EdgeS004G030082P07LogUp q11EdgeS004G030082P07LogY q11EdgeS004G030082P07LogH0 q11EdgeS004G030082P07LogP6 q11EdgeS004G030082P07LogPositive
    q11EdgeS004G030082P07LogDown_exact q11EdgeS004G030082P07LogUp_exact q11EdgeS004G030082P07LogY_exact q11EdgeS004G030082P07LogH0_exact q11EdgeS004G030082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P07LogDown = N3.frac (784241297967) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P07LogUp = N3.frac (49015081123) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G030082P07LogY = N3.frac (-315270329809) (1883752925743) := rfl
  have hBridge7 : q11EdgeS004G030082P07LogH0 = N3.frac (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892) (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785) := rfl
  have hBridge8 : q11EdgeS004G030082P07LogP6 = N3.frac (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881) (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (784241297967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784241297966 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1883752925743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883752925742 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-315270329809 : Int) * 1 < (0 : Int) * 1883752925743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315270329808 rfl
  have hBridge16 : q11EdgeS004G030082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082P07LogY) = N3.frac (315270329809) (1883752925743) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-315270329809) (1883752925743))
  have hInt18 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-315270329809 : Int) * (1968102118164584965320640404680019025624637334487491904876995797298517713777087486309776408561994285885696176080632932966406892 : Int) * (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) = (-620484203891540191760241127818560825321074234679886222835788120591410590849331034916329980668387469933956867108511281753786089558530643628 : Int) * 1883752925743 * 1949587076898742667818391176902236072244884391186105012919200684495302938085762517801705738089256862926365490124760135663887785 := rfl
  have hBridge22 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0) = N3.frac (-620484203891540191760241127818560825321074234679886222835788120591410590849331034916329980668387469933956867108511281753786089558530643628) (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-620484203891540191760241127818560825321074234679886222835788120591410590849331034916329980668387469933956867108511281753786089558530643628 : Int) * (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) = (-1240968407783080383520482255637121650642148469359772445671576241182821181698662069832659961336774939867913734217022563507572179117061287256 : Int) * 1 * 3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) = N3.frac (-1240968407783080383520482255637121650642148469359772445671576241182821181698662069832659961336774939867913734217022563507572179117061287256) (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3761068281208157600233768405065742253361412366800042705571731885687507068649741678047666644424146342555886331249376140398246772222760999553077673827743517599343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315270329809 : Int) * (964266797386677222093492447191114382349659288358072744641152984204145548491409510902795501618239605881603916491492617880928366525164754881 : Int) * (3761068281208157600233768405065742253361412366800042705571731885687507068649741678047666644424146342555886331249376140398246772222760999553077673827743517599343 : Int) = (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * 1883752925743 * 1996582582466167499891954223585887870744565760308948343457613087182598824563508375917706894133841952874176299030226137654856595349521513925921675201 := rfl
  have hBridge32 : ((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) = N3.frac (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729) (3761068281208157600233768405065742253361412366800042705571731885687507068649741678047666644424146342555886331249376140398246772222760999553077673827743517599343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1883752925743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-315270329809 : Int) * (-315270329809 : Int) * (3548525085245312472102049 : Int) = (99395380857875633976481 : Int) * 1883752925743 * 1883752925743 := rfl
  have hBridge37 : (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) = N3.frac (99395380857875633976481) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082P07LogY ^ 2) = (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogY) := pow_two q11EdgeS004G030082P07LogY
  have hBridge39 : (q11EdgeS004G030082P07LogY ^ 2) = N3.frac (99395380857875633976481) (3548525085245312472102049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3548525085245312472102049 - (99395380857875633976481 : Int) * 1) * (3548525085245312472102049 : Int) = (3449129704387436838125568 : Int) * 1 * 3548525085245312472102049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2)) = N3.frac (3449129704387436838125568) (3548525085245312472102049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3761068281208157600233768405065742253361412366800042705571731885687507068649741678047666644424146342555886331249376140398246772222760999553077673827743517599343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3548525085245312472102049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3655719493962000328525176898629501860585017434841849031950181054602311171601601813397751164910839271977341276183918302612443367409170873182660778016720579198976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3449129704387436838125568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * 3548525085245312472102049 * (3655719493962000328525176898629501860585017434841849031950181054602311171601601813397751164910839271977341276183918302612443367409170873182660778016720579198976 : Int) = (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * 3761068281208157600233768405065742253361412366800042705571731885687507068649741678047666644424146342555886331249376140398246772222760999553077673827743517599343 * (3449129704387436838125568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))) = N3.frac (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729) (3655719493962000328525176898629501860585017434841849031950181054602311171601601813397751164910839271977341276183918302612443367409170873182660778016720579198976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3655719493962000328525176898629501860585017434841849031950181054602311171601601813397751164910839271977341276183918302612443367409170873182660778016720579198976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * (1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 : Int) = (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * 1 * 3655719493962000328525176898629501860585017434841849031950181054602311171601601813397751164910839271977341276183918302612443367409170873182660778016720579198976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2)))) = N3.frac (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729) (1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G030082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G030082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49015081123 : Int) * 1099511627776 - (784241297967 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G030082P07LogUp - q11EdgeS004G030082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (784241297967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (784241297967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (784241297967 : Int) = (1 : Int) * 1099511627776 * (784241297967 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082P07LogUp - q11EdgeS004G030082P07LogDown) / q11EdgeS004G030082P07LogDown) = N3.frac (1) (784241297967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1240968407783080383520482255637121650642148469359772445671576241182821181698662069832659961336774939867913734217022563507572179117061287256 : Int) * 1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 - (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * 3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255) * (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) = (-713376833266292810735108058554814437781741578703968537585288661961582280869282796653495619017339054933814059295618506070587287654029777218935127108992731700320563 : Int) * 3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 * 1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) = N3.frac (-713376833266292810735108058554814437781741578703968537585288661961582280869282796653495619017339054933814059295618506070587287654029777218935127108992731700320563) (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-713376833266292810735108058554814437781741578703968537585288661961582280869282796653495619017339054933814059295618506070587287654029777218935127108992731700320563 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640) * (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 : Int) = (71523690268977282047005149374610186796990346516584545156095130650841137272365935544998373710628458076915768584220322761211335819949274901676838450747495570421005019948424874813 : Int) * 2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogK : Rat) * L2.lo)) = N3.frac (71523690268977282047005149374610186796990346516584545156095130650841137272365935544998373710628458076915768584220322761211335819949274901676838450747495570421005019948424874813) (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1240968407783080383520482255637121650642148469359772445671576241182821181698662069832659961336774939867913734217022563507572179117061287256 : Int) * 1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 + (304004711235965907112043305258593146977620412199429828290630138684065534457925878905603719135263993756279442958178971782009096805492327569395512547729 : Int) * 3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255) * (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) = (-713376832564041927780026813125994402634391409185665385404605758610226660509091412055686838745394463731354233718612992837193862837588763598247850423689097715066573 : Int) * 3672540360098749627460963550472844284570173689861618640094983102678995166960159126762049304841588890014182900795865079642942212663789749255 * 1827859746981000164262588449314750930292508717420924515975090527301155585800800906698875582455419635988670638091959151306221683704585436591330389008360289599488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) = N3.frac (-713376832564041927780026813125994402634391409185665385404605758610226660509091412055686838745394463731354233718612992837193862837588763598247850423689097715066573) (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (784241297967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-713376832564041927780026813125994402634391409185665385404605758610226660509091412055686838745394463731354233718612992837193862837588763598247850423689097715066573 : Int) * 784241297967 + (1 : Int) * 2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640) * (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) = (-713376832561349927227089990857333150885539541616457165515113227610788674928772880774067904441923714694428937293091865321873431411183238749503939338211505759528653 : Int) * 2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 * 784241297967 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogUp - q11EdgeS004G030082P07LogDown) / q11EdgeS004G030082P07LogDown)) = N3.frac (-713376832561349927227089990857333150885539541616457165515113227610788674928772880774067904441923714694428937293091865321873431411183238749503939338211505759528653) (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-713376832561349927227089990857333150885539541616457165515113227610788674928772880774067904441923714694428937293091865321873431411183238749503939338211505759528653 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640) * (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 : Int) = (71523690336205874300702472764163670958932382835026881180824218663480638248590944074514646186540100655672322548860239222038283111308485038966827332379348876242890758254914450627 : Int) * 2111178007763055189723289658958537324487847568621167815951229559032834701599925047237201297736009679566914586996212819758686044678796179262986599304656134487408640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogUp - q11EdgeS004G030082P07LogDown) / q11EdgeS004G030082P07LogDown)) + ((q11EdgeS004G030082P07LogK : Rat) * L2.hi)) = N3.frac (71523690336205874300702472764163670958932382835026881180824218663480638248590944074514646186540100655672322548860239222038283111308485038966827332379348876242890758254914450627) (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (390593309975 : Int) * 201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 ≤ (71523690268977282047005149374610186796990346516584545156095130650841137272365935544998373710628458076915768584220322761211335819949274901676838450747495570421005019948424874813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79718117039427291692733997810969988661521931714384279238304397982437911809990561578415139563965928705471946109565778710257460533210252216960869309612828705359985672890653605888 rfl
  have hInt115 : (71523690268977282047005149374610186796990346516584545156095130650841137272365935544998373710628458076915768584220322761211335819949274901676838450747495570421005019948424874813 : Int) * 1099511627776 < ((390593309975 : Int)+1) * 201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121619507297106749685600968749254289262810455124640056236780818447542814584655610681602379217315511988089091621243701933843305141266006944319438393849403358640014327109346394111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogK : Rat) * L2.lo))) = N3.frac (390593309975) 1099511627776 := root129_rdn_cert (390593309975 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((390593310343 : Int)-1) * 201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 < (71523690336205874300702472764163670958932382835026881180824218663480638248590944074514646186540100655672322548860239222038283111308485038966827332379348876242890758254914450627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107428887483162500306030394917783532282179133134297710075256548825011528902766234021541628152206121858191992450980137692595735581779252619068757594841986868607896760517553815551 rfl
  have hInt119 : (71523690336205874300702472764163670958932382835026881180824218663480638248590944074514646186540100655672322548860239222038283111308485038966827332379348876242890758254914450627 : Int) * 1099511627776 ≤ (390593310343 : Int) * 201337624336534041378334966560224277924332386839024335475085216429980726394646172260017518781281440693561037730809480644100765674476259161280307703462232064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93908736853371541072304571642440745642153253704726625399828667604969197491879938238475890629075318835369045279829342951505030092697006542211550108620245195392103239482446184448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogUp - q11EdgeS004G030082P07LogDown) / q11EdgeS004G030082P07LogDown)) + ((q11EdgeS004G030082P07LogK : Rat) * L2.hi))) = N3.frac (390593310343) 1099511627776 := root129_rup_cert (390593310343 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082P07LogPositive.lo = N3.frac (390593309975) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G030082P07LogPositive.hi = N3.frac (390593310343) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (390593309975 : Int) * 1099511627776 = (390593309975 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogK : Rat) * L2.lo))) = q11EdgeS004G030082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (390593310343 : Int) * 1099511627776 = (390593310343 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082P07LogY * q11EdgeS004G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P07LogY) * q11EdgeS004G030082P07LogP6) / ((1 : Rat) - (q11EdgeS004G030082P07LogY ^ 2))))) + ((q11EdgeS004G030082P07LogUp - q11EdgeS004G030082P07LogDown) / q11EdgeS004G030082P07LogDown)) + ((q11EdgeS004G030082P07LogK : Rat) * L2.hi))) = q11EdgeS004G030082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082P07LogValue : QI := ⟨((390593309975 : Rat) / 1099511627776), ((390593310343 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082P07LogValue_exact : logI q11EdgeS004G030082P07LogArgument = q11EdgeS004G030082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P07LogArgument q11EdgeS004G030082P07LogK q11EdgeS004G030082P07LogPositive q11EdgeS004G030082P07LogValue q11EdgeS004G030082P07LogK_exact q11EdgeS004G030082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P07LogArgument = N3.frac (886347961088455352355297345147778529636009) (621332931585112381103883311344043437890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (621332931585112381103883311344043437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621332931585112381103883311344043437890624 rfl
  have hInt7 : (0 : Int) * 621332931585112381103883311344043437890625 < (886347961088455352355297345147778529636009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886347961088455352355297345147778529636008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P07LogPositive.lo = N3.frac (390593309975) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082P07LogPositive.hi = N3.frac (390593310343) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082P07LogValue.lo = N3.frac (390593309975) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082P07LogValue.hi = N3.frac (390593310343) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (390593309975 : Int) * 1099511627776 = (390593309975 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082P07LogPositive.lo = q11EdgeS004G030082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390593310343 : Int) * 1099511627776 = (390593310343 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082P07LogPositive.hi = q11EdgeS004G030082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P07AtanMagnitude : Rat := ((592702750305215606003 : Rat) / 731472084818750000000)
def q11EdgeS004G030082P07AtanReduced : Rat := ((592702750305215606003 : Rat) / 731472084818750000000)
def q11EdgeS004G030082P07AtanRatio : Rat := ((176394746764612424012 : Rat) / 4703996590190646818009)
def q11EdgeS004G030082P07AtanDown : Rat := ((20615244019 : Rat) / 549755813888)
def q11EdgeS004G030082P07AtanUp : Rat := ((41230488039 : Rat) / 1099511627776)
def q11EdgeS004G030082P07AtanIndex : Nat := 3
theorem q11EdgeS004G030082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P07AtanArgument = q11EdgeS004G030082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P07AtanArgument = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt5 : (0 : Int) * 731472084818750000000 ≤ (592702750305215606003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592702750305215606003 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P07AtanMagnitude = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hInt8 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (592702750305215606003 : Int) * 731472084818750000000 = (592702750305215606003 : Int) * 731472084818750000000 := rfl
  have hBridge11 : q11EdgeS004G030082P07AtanArgument = q11EdgeS004G030082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P07AtanMagnitude = q11EdgeS004G030082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P07AtanMagnitude = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (592702750305215606003 : Int) * 1 ≤ (1 : Int) * 731472084818750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138769334513534393997 rfl
  have hBridge6 : q11EdgeS004G030082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P07AtanReduced = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hInt8 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (592702750305215606003 : Int) * 731472084818750000000 = (592702750305215606003 : Int) * 731472084818750000000 := rfl
  have hBridge11 : q11EdgeS004G030082P07AtanMagnitude = q11EdgeS004G030082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P07AtanIndex_exact : atIdx q11EdgeS004G030082P07AtanReduced = q11EdgeS004G030082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P07AtanReduced = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt12 : (1 : Int) * 731472084818750000000 ≤ (592702750305215606003 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4010149917622974848024 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt24 : (3 : Int) * 731472084818750000000 ≤ (592702750305215606003 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2547205747985474848024 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt36 : (5 : Int) * 731472084818750000000 ≤ (592702750305215606003 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1084261578347974848024 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P07AtanIndex]
theorem q11EdgeS004G030082P07AtanRatio_exact : (q11EdgeS004G030082P07AtanReduced - (q11EdgeS004G030082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P07AtanReduced * ((q11EdgeS004G030082P07AtanIndex : Rat) / 4)) = q11EdgeS004G030082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P07AtanReduced = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((592702750305215606003 : Int) * 4 - (3 : Int) * 731472084818750000000) * (731472084818750000000 : Int) = (44098686691153106003 : Int) * 731472084818750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P07AtanReduced - ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (44098686691153106003) (731472084818750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (592702750305215606003 : Int) * (3 : Int) * (2925888339275000000000 : Int) = (1778108250915646818009 : Int) * 731472084818750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P07AtanReduced * ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1778108250915646818009) (2925888339275000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2925888339275000000000 + (1778108250915646818009 : Int) * 1) * (2925888339275000000000 : Int) = (4703996590190646818009 : Int) * 1 * 2925888339275000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P07AtanReduced * ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4703996590190646818009) (2925888339275000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (731472084818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4703996590190646818009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4703996590190646818009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (44098686691153106003 : Int) * 2925888339275000000000 * (4703996590190646818009 : Int) = (176394746764612424012 : Int) * 731472084818750000000 * (4703996590190646818009 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P07AtanReduced - ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P07AtanReduced * ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (176394746764612424012) (4703996590190646818009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P07AtanRatio = N3.frac (176394746764612424012) (4703996590190646818009) := rfl
  have hInt35 : (4703996590190646818009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4703996590190646818009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (176394746764612424012 : Int) * 4703996590190646818009 = (176394746764612424012 : Int) * 4703996590190646818009 := rfl
  have hBridge38 : ((q11EdgeS004G030082P07AtanReduced - ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P07AtanReduced * ((q11EdgeS004G030082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P07AtanDown_exact : rdn q11EdgeS004G030082P07AtanRatio = q11EdgeS004G030082P07AtanDown := by
  have hBridge1 : q11EdgeS004G030082P07AtanRatio = N3.frac (176394746764612424012) (4703996590190646818009) := rfl
  have hInt2 : 0 < (4703996590190646818009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41230488038 : Int) * 4703996590190646818009 ≤ (176394746764612424012 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3646064069784391080970 rfl
  have hInt4 : (176394746764612424012 : Int) * 1099511627776 < ((41230488038 : Int)+1) * 4703996590190646818009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057932520406255737038 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P07AtanRatio) = N3.frac (41230488038) 1099511627776 := root129_rdn_cert (41230488038 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41230488038 : Int) * 549755813888 = (20615244019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P07AtanRatio) = q11EdgeS004G030082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P07AtanUp_exact : rup q11EdgeS004G030082P07AtanRatio = q11EdgeS004G030082P07AtanUp := by
  have hBridge1 : q11EdgeS004G030082P07AtanRatio = N3.frac (176394746764612424012) (4703996590190646818009) := rfl
  have hInt2 : 0 < (4703996590190646818009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41230488039 : Int)-1) * 4703996590190646818009 < (176394746764612424012 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3646064069784391080969 rfl
  have hInt4 : (176394746764612424012 : Int) * 1099511627776 ≤ (41230488039 : Int) * 4703996590190646818009 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057932520406255737039 rfl
  have hBridge5 : (rup q11EdgeS004G030082P07AtanRatio) = N3.frac (41230488039) 1099511627776 := root129_rup_cert (41230488039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P07AtanUp = N3.frac (41230488039) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41230488039 : Int) * 1099511627776 = (41230488039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P07AtanRatio) = q11EdgeS004G030082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P07AtanH0 : Rat := ((8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G030082P07AtanH1 : Rat := ((9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G030082P07AtanH2 : Rat := ((19112445932047992733732885823936360043169208973994199551173042944141722717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G030082P07AtanH3 : Rat := ((9033162507977947840611008321763742994108760582319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G030082P07AtanH4 : Rat := ((3320721109366563992990735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G030082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P07AtanP1 : Rat := ((424988285962915272361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G030082P07AtanP2 : Rat := ((180615043205696646329224403516058810514321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G030082P07AtanP3 : Rat := ((76759277631106903474615793377287211225174785293176096205981881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G030082P07AtanP4 : Rat := ((32621793832195666285728425906494653780742395855201446209983604260181866700546091041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G030082P07AtanP5 : Rat := ((13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G030082P07AtanP6 : Rat := ((5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G030082P07AtanH6_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 6 0 = q11EdgeS004G030082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P07AtanH5_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 5 1 = q11EdgeS004G030082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-424988285962915272361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH6)) = q11EdgeS004G030082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P07AtanDown ^ 2) 5 0 q11EdgeS004G030082P07AtanH6 q11EdgeS004G030082P07AtanH5 q11EdgeS004G030082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f6b0fdc972c045a : q11EdgeS004G030082P07AtanH4 = N3.frac (3320721109366563992990735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanH4_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 4 2 = q11EdgeS004G030082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH4 = N3.frac (3320721109366563992990735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f6b0fdc972c045a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-424988285962915272361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-424988285962915272361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH5) = N3.frac (-424988285962915272361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-424988285962915272361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320721109366563992990735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH5)) = N3.frac (3320721109366563992990735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320721109366563992990735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320721109366563992990735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH5)) = q11EdgeS004G030082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P07AtanDown ^ 2) 4 1 q11EdgeS004G030082P07AtanH5 q11EdgeS004G030082P07AtanH4 q11EdgeS004G030082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b6a923991aca9b9 : q11EdgeS004G030082P07AtanH3 = N3.frac (9033162507977947840611008321763742994108760582319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanH3_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 3 3 = q11EdgeS004G030082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH3 = N3.frac (9033162507977947840611008321763742994108760582319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b6a923991aca9b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P07AtanH4 = N3.frac (3320721109366563992990735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f6b0fdc972c045a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-424988285962915272361 : Int) * (3320721109366563992990735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1411267572430566539184511524036884287474575335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH4) = N3.frac (-1411267572430566539184511524036884287474575335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1411267572430566539184511524036884287474575335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033162507977947840611008321763742994108760582319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH4)) = N3.frac (9033162507977947840611008321763742994108760582319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033162507977947840611008321763742994108760582319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033162507977947840611008321763742994108760582319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH4)) = q11EdgeS004G030082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P07AtanDown ^ 2) 3 2 q11EdgeS004G030082P07AtanH4 q11EdgeS004G030082P07AtanH3 q11EdgeS004G030082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d80bf784c58d4fb : q11EdgeS004G030082P07AtanH2 = N3.frac (19112445932047992733732885823936360043169208973994199551173042944141722717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanH2_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 2 4 = q11EdgeS004G030082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH2 = N3.frac (19112445932047992733732885823936360043169208973994199551173042944141722717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d80bf784c58d4fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P07AtanH3 = N3.frac (9033162507977947840611008321763742994108760582319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b6a923991aca9b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-424988285962915272361 : Int) * (9033162507977947840611008321763742994108760582319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3838988251090017007251485259110902205053019372422395947494840845985159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH3) = N3.frac (-3838988251090017007251485259110902205053019372422395947494840845985159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3838988251090017007251485259110902205053019372422395947494840845985159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112445932047992733732885823936360043169208973994199551173042944141722717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH3)) = N3.frac (19112445932047992733732885823936360043169208973994199551173042944141722717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112445932047992733732885823936360043169208973994199551173042944141722717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112445932047992733732885823936360043169208973994199551173042944141722717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH3)) = q11EdgeS004G030082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P07AtanDown ^ 2) 2 3 q11EdgeS004G030082P07AtanH3 q11EdgeS004G030082P07AtanH2 q11EdgeS004G030082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a7e5157a7d41054 : q11EdgeS004G030082P07AtanH1 = N3.frac (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanH1_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 1 5 = q11EdgeS004G030082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH1 = N3.frac (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a7e5157a7d41054
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P07AtanH2 = N3.frac (19112445932047992733732885823936360043169208973994199551173042944141722717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d80bf784c58d4fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-424988285962915272361 : Int) * (19112445932047992733732885823936360043169208973994199551173042944141722717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8122565637219969049744480216141276309267204110763641044003351285914116138042746584423795924837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH2) = N3.frac (-8122565637219969049744480216141276309267204110763641044003351285914116138042746584423795924837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8122565637219969049744480216141276309267204110763641044003351285914116138042746584423795924837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH2)) = N3.frac (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH2)) = q11EdgeS004G030082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P07AtanDown ^ 2) 1 4 q11EdgeS004G030082P07AtanH2 q11EdgeS004G030082P07AtanH1 q11EdgeS004G030082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_51889100665c1ee7 : q11EdgeS004G030082P07AtanH0 = N3.frac (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanH0_exact : hsum (-q11EdgeS004G030082P07AtanDown ^ 2) 0 6 = q11EdgeS004G030082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge8 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (-424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P07AtanH0 = N3.frac (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51889100665c1ee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P07AtanH1 = N3.frac (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a7e5157a7d41054
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-424988285962915272361 : Int) * (9628850194084073566755919858166017678245903590115540848365500777755741287286331609964487182246043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4092148539777474478109164803584556383792427777641441777202952952167265821676337326838867067288746059236396939059517523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH1) = N3.frac (-4092148539777474478109164803584556383792427777641441777202952952167265821676337326838867067288746059236396939059517523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4092148539777474478109164803584556383792427777641441777202952952167265821676337326838867067288746059236396939059517523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH1)) = N3.frac (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P07AtanDown ^ 2)) * q11EdgeS004G030082P07AtanH1)) = q11EdgeS004G030082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P07AtanDown ^ 2) 0 5 q11EdgeS004G030082P07AtanH1 q11EdgeS004G030082P07AtanH0 q11EdgeS004G030082P07AtanH1_exact hBridge33
theorem q11EdgeS004G030082P07AtanP0_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3013f4fabf4eb574 : q11EdgeS004G030082P07AtanP1 = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanP1_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP1 = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3013f4fabf4eb574
  have hBridge2 : q11EdgeS004G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge10 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (424988285962915272361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07AtanP0 * (q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424988285962915272361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (424988285962915272361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P07AtanP0 * (q11EdgeS004G030082P07AtanDown ^ 2)) = q11EdgeS004G030082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07AtanDown ^ 2) 0 q11EdgeS004G030082P07AtanP0 q11EdgeS004G030082P07AtanP1 q11EdgeS004G030082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_feb2f1e2badec6fd : q11EdgeS004G030082P07AtanP2 = N3.frac (180615043205696646329224403516058810514321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanP2_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP2 = N3.frac (180615043205696646329224403516058810514321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_feb2f1e2badec6fd
  have hBridge2 : q11EdgeS004G030082P07AtanP1 = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3013f4fabf4eb574
  have hBridge3 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge10 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424988285962915272361 : Int) * (424988285962915272361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (180615043205696646329224403516058810514321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07AtanP1 * (q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (180615043205696646329224403516058810514321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180615043205696646329224403516058810514321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (180615043205696646329224403516058810514321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P07AtanP1 * (q11EdgeS004G030082P07AtanDown ^ 2)) = q11EdgeS004G030082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07AtanDown ^ 2) 1 q11EdgeS004G030082P07AtanP1 q11EdgeS004G030082P07AtanP2 q11EdgeS004G030082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca4e1ca32ec2b00e : q11EdgeS004G030082P07AtanP3 = N3.frac (76759277631106903474615793377287211225174785293176096205981881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanP3_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP3 = N3.frac (76759277631106903474615793377287211225174785293176096205981881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca4e1ca32ec2b00e
  have hBridge2 : q11EdgeS004G030082P07AtanP2 = N3.frac (180615043205696646329224403516058810514321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_feb2f1e2badec6fd
  have hBridge3 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge10 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180615043205696646329224403516058810514321 : Int) * (424988285962915272361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (76759277631106903474615793377287211225174785293176096205981881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07AtanP2 * (q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (76759277631106903474615793377287211225174785293176096205981881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76759277631106903474615793377287211225174785293176096205981881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (76759277631106903474615793377287211225174785293176096205981881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P07AtanP2 * (q11EdgeS004G030082P07AtanDown ^ 2)) = q11EdgeS004G030082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07AtanDown ^ 2) 2 q11EdgeS004G030082P07AtanP2 q11EdgeS004G030082P07AtanP3 q11EdgeS004G030082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb59f6937aa64045 : q11EdgeS004G030082P07AtanP4 = N3.frac (32621793832195666285728425906494653780742395855201446209983604260181866700546091041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanP4_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP4 = N3.frac (32621793832195666285728425906494653780742395855201446209983604260181866700546091041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb59f6937aa64045
  have hBridge2 : q11EdgeS004G030082P07AtanP3 = N3.frac (76759277631106903474615793377287211225174785293176096205981881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca4e1ca32ec2b00e
  have hBridge3 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge10 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76759277631106903474615793377287211225174785293176096205981881 : Int) * (424988285962915272361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (32621793832195666285728425906494653780742395855201446209983604260181866700546091041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07AtanP3 * (q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (32621793832195666285728425906494653780742395855201446209983604260181866700546091041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32621793832195666285728425906494653780742395855201446209983604260181866700546091041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (32621793832195666285728425906494653780742395855201446209983604260181866700546091041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P07AtanP3 * (q11EdgeS004G030082P07AtanDown ^ 2)) = q11EdgeS004G030082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07AtanDown ^ 2) 3 q11EdgeS004G030082P07AtanP3 q11EdgeS004G030082P07AtanP4 q11EdgeS004G030082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c91f4f66ef10b09 : q11EdgeS004G030082P07AtanP5 = N3.frac (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanP5_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP5 = N3.frac (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1c91f4f66ef10b09
  have hBridge2 : q11EdgeS004G030082P07AtanP4 = N3.frac (32621793832195666285728425906494653780742395855201446209983604260181866700546091041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb59f6937aa64045
  have hBridge3 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge10 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32621793832195666285728425906494653780742395855201446209983604260181866700546091041 : Int) * (424988285962915272361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07AtanP4 * (q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P07AtanP4 * (q11EdgeS004G030082P07AtanDown ^ 2)) = q11EdgeS004G030082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07AtanDown ^ 2) 4 q11EdgeS004G030082P07AtanP4 q11EdgeS004G030082P07AtanP5 q11EdgeS004G030082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6f95ca37166b3684 : q11EdgeS004G030082P07AtanP6 = N3.frac (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanP6_exact : (q11EdgeS004G030082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P07AtanP6 = N3.frac (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f95ca37166b3684
  have hBridge2 : q11EdgeS004G030082P07AtanP5 = N3.frac (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1c91f4f66ef10b09
  have hBridge3 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20615244019 : Int) * (20615244019 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (424988285962915272361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P07AtanDown ^ 2) = (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanDown) := pow_two q11EdgeS004G030082P07AtanDown
  have hBridge10 : (q11EdgeS004G030082P07AtanDown ^ 2) = N3.frac (424988285962915272361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13863880245780437492037123633916785750978584705367133435991659948460838810701153876318190367178417017801 : Int) * (424988285962915272361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P07AtanP5 * (q11EdgeS004G030082P07AtanDown ^ 2)) = N3.frac (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P07AtanP5 * (q11EdgeS004G030082P07AtanDown ^ 2)) = q11EdgeS004G030082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P07AtanDown ^ 2) 5 q11EdgeS004G030082P07AtanP5 q11EdgeS004G030082P07AtanP6 q11EdgeS004G030082P07AtanP5_exact hBridge19
def q11EdgeS004G030082P07AtanSeries : QI := ⟨((707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981 : Rat) / (45045 * 2 ^ 507)), ((707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G030082P07AtanShifted : QI := ⟨((1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G030082P07AtanPositive : QI := ⟨((1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G030082P07AtanValue : QI := ⟨((748748130263 : Rat) / 1099511627776), ((748748130265 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_de78f43c864fc697 : q11EdgeS004G030082P07AtanSeries.lo = N3.frac (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5bc7fe90d36751b : q11EdgeS004G030082P07AtanSeries.hi = N3.frac (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanSeries_exact : atser q11EdgeS004G030082P07AtanRatio = q11EdgeS004G030082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P07AtanRatio q11EdgeS004G030082P07AtanDown q11EdgeS004G030082P07AtanUp q11EdgeS004G030082P07AtanH0 q11EdgeS004G030082P07AtanP6 q11EdgeS004G030082P07AtanSeries
    q11EdgeS004G030082P07AtanDown_exact q11EdgeS004G030082P07AtanUp_exact q11EdgeS004G030082P07AtanH0_exact q11EdgeS004G030082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P07AtanDown = N3.frac (20615244019) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G030082P07AtanUp = N3.frac (41230488039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082P07AtanH0 = N3.frac (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51889100665c1ee7
  have hBridge7 : q11EdgeS004G030082P07AtanP6 = N3.frac (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f95ca37166b3684
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20615244019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20615244019 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20615244019 : Int) * (8733696745572662235636890767804263241030690552840776011307010592373363994225545087860388817615990146446041426191379998637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (180047289597926589883120581056733155542359498814890611126415526487194639096868118909528710079372522705284689617518076466257642402103 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanH0) = N3.frac (180047289597926589883120581056733155542359498814890611126415526487194639096868118909528710079372522705284689617518076466257642402103) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20615244019 : Int) * (5891986702449348639136515918161925281696837594274436148175155066815299275217986859566390744642576922720313479061687300298161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) = N3.frac (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) / (13 : Rat)) = N3.frac (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((180047289597926589883120581056733155542359498814890611126415526487194639096868118909528710079372522705284689617518076466257642402103 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanH0) - ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) / (13 : Rat))) = N3.frac (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((180047289597926589883120581056733155542359498814890611126415526487194639096868118909528710079372522705284689617518076466257642402103 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (121464743627696467183404849106385923637025621386580418448265263255561643761132638527896629731909840198857367659031530849519920471949059 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (707407405726339176688330322744425901405585322047229984371161321625543633883982261563879377482955179825687638271511938268948058900513579394137448245379325851 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanH0) + ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) / (13 : Rat))) = N3.frac (707407405726339176688330322744425901405585322047229984371161321625543633883982261563879377482955179825687638271511938268948058900513579394137448245379325851) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41230488039 : Int) * 549755813888 - (20615244019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G030082P07AtanUp - q11EdgeS004G030082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((707407405726339176688330322744425901405585322047229984371161321625543633883982261563879377482955179825687638271511938268948058900513579394137448245379325851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanH0) + ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P07AtanUp - q11EdgeS004G030082P07AtanDown)) = N3.frac (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082P07AtanSeries.lo = N3.frac (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de78f43c864fc697
  have hBridge52 : q11EdgeS004G030082P07AtanSeries.hi = N3.frac (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5bc7fe90d36751b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanH0) - ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) / (13 : Rat))) = q11EdgeS004G030082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanH0) + ((q11EdgeS004G030082P07AtanDown * q11EdgeS004G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P07AtanUp - q11EdgeS004G030082P07AtanDown)) = q11EdgeS004G030082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a4289084177f1dc : q11EdgeS004G030082P07AtanShifted.lo = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69c638031ef1d948 : q11EdgeS004G030082P07AtanShifted.hi = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanShifted_exact : atanS q11EdgeS004G030082P07AtanReduced = q11EdgeS004G030082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P07AtanReduced q11EdgeS004G030082P07AtanRatio q11EdgeS004G030082P07AtanIndex q11EdgeS004G030082P07AtanSeries q11EdgeS004G030082P07AtanShifted
    q11EdgeS004G030082P07AtanIndex_exact q11EdgeS004G030082P07AtanRatio_exact q11EdgeS004G030082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P07AtanSeries.lo = N3.frac (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de78f43c864fc697
  have hBridge9 : q11EdgeS004G030082P07AtanSeries.hi = N3.frac (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5bc7fe90d36751b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (707407405726339175846579649404489383824589717739975533566573765416541334037503987202837186218305994827363994229376745690866501023425070606964399374772346981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P07AtanSeries.lo) = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (707407405743504601914036361570424930606761246881512894934679830596545919680652777918266138024742190129947281318496118458445588359537682673492128520235507611 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P07AtanSeries.hi) = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P07AtanShifted.lo = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a4289084177f1dc
  have hBridge21 : q11EdgeS004G030082P07AtanShifted.hi = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69c638031ef1d948
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P07AtanSeries.lo) = q11EdgeS004G030082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P07AtanSeries.hi) = q11EdgeS004G030082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0f4e025a6f95b77d : q11EdgeS004G030082P07AtanPositive.lo = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7ac53c67f20d423 : q11EdgeS004G030082P07AtanPositive.hi = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P07AtanPositive_exact : atanP q11EdgeS004G030082P07AtanMagnitude = q11EdgeS004G030082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P07AtanMagnitude q11EdgeS004G030082P07AtanReduced q11EdgeS004G030082P07AtanShifted q11EdgeS004G030082P07AtanPositive
    q11EdgeS004G030082P07AtanReduced_exact q11EdgeS004G030082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P07AtanMagnitude = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hInt5 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (592702750305215606003 : Int) * 1 ≤ (1 : Int) * 731472084818750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138769334513534393997 rfl
  have hBridge8 : q11EdgeS004G030082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P07AtanShifted.lo = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a4289084177f1dc
  have hBridge10 : q11EdgeS004G030082P07AtanShifted.hi = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69c638031ef1d948
  have hBridge11 : q11EdgeS004G030082P07AtanPositive.lo = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f4e025a6f95b77d
  have hBridge12 : q11EdgeS004G030082P07AtanPositive.hi = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7ac53c67f20d423
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G030082P07AtanShifted.lo = q11EdgeS004G030082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G030082P07AtanShifted.hi = q11EdgeS004G030082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G030082P07AtanValue_exact : atanI q11EdgeS004G030082P07AtanArgument = q11EdgeS004G030082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P07AtanArgument q11EdgeS004G030082P07AtanMagnitude q11EdgeS004G030082P07AtanPositive q11EdgeS004G030082P07AtanValue
    q11EdgeS004G030082P07AtanMagnitude_exact q11EdgeS004G030082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P07AtanArgument = N3.frac (592702750305215606003) (731472084818750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (731472084818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731472084818749999999 rfl
  have hInt7 : (0 : Int) * 731472084818750000000 ≤ (592702750305215606003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592702750305215606003 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P07AtanPositive.lo = N3.frac (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f4e025a6f95b77d
  have hBridge10 : q11EdgeS004G030082P07AtanPositive.hi = N3.frac (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7ac53c67f20d423
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (748748130263 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 904560152513042717416031698563307067388398892018367529589240990769159308224647342709864076251248829361689699602997969115034067079887039078964336262242689764621507574628352 rfl
  have hInt13 : (1225717548649345196999151115417413863164355929955048055438006085489960805961906027633780507380846555503909188876228715103156319910918473878732103711920319539069287829774677 : Int) * 1099511627776 < ((748748130263 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 895365139633950819385044105801917588514904830686830876688528292383799027457097839476621535428687117401758673035258175887531744945374283309795228255133310235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P07AtanPositive.lo) = N3.frac (748748130263) 1099511627776 := root129_rdn_cert (748748130263 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((748748130265 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 904560242756036910069492297977013963162339880525658627338033777014750691586746890717285925085778640561294279623737531386057319683569552009984995632594031232610485170864127 rfl
  have hInt17 : (1225717548650982219598021421126997031740655480752311969494401682110844542275130817515862770965402602148515497856850851974562244111356776187916162247931554279693826202885803 : Int) * 1099511627776 ≤ (748748130265 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 895365049390956626731583506388210692740963842179539778939735506138207644094998291469199686594157306202154093014518613616508492341691770378774568884781968767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS004G030082P07AtanPositive.hi) = N3.frac (748748130265) 1099511627776 := root129_rup_cert (748748130265 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P07AtanValue.lo = N3.frac (748748130263) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082P07AtanValue.hi = N3.frac (748748130265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748748130263 : Int) * 1099511627776 = (748748130263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P07AtanPositive.lo) = q11EdgeS004G030082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (748748130265 : Int) * 1099511627776 = (748748130265 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P07AtanPositive.hi) = q11EdgeS004G030082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P07 : EV := ⟨⟨((7458105395 : Rat) / 549755813888), ((14916210931 : Rat) / 1099511627776)⟩, ⟨((390593309975 : Rat) / 2199023255552), ((390593310343 : Rat) / 2199023255552)⟩, ⟨((748748130263 : Rat) / 1099511627776), ((748748130265 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082P07AtU_exact : edge q11EdgeS004G030082P07U q11EdgeS004G030082Y = q11EdgeS004G030082P07 := by
  refine q11Edge082_exact q11EdgeS004G030082P07U q11EdgeS004G030082Y q11EdgeS004G030082P07LogArgument q11EdgeS004G030082P07AtanArgument q11EdgeS004G030082P07LogValue q11EdgeS004G030082P07AtanValue q11EdgeS004G030082P07
    q11EdgeS004G030082P07LogArgument_exact q11EdgeS004G030082P07AtanArgument_exact q11EdgeS004G030082P07LogValue_exact q11EdgeS004G030082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P07U = N3.frac (592702750305215606003) (788246745369184750625) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (788246745369184750625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788246745369184750624 rfl
  have hInt18 : (0 : Int) * 788246745369184750625 ≤ (592702750305215606003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592702750305215606003 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P07LogValue.lo = N3.frac (390593309975) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082P07LogValue.hi = N3.frac (390593310343) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (390593309975 : Int) * (2199023255552 : Int) = (390593309975 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) = N3.frac (390593309975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (390593310343 : Int) * (2199023255552 : Int) = (390593310343 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) = N3.frac (390593310343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P07AtanValue.lo = N3.frac (748748130263) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082P07AtanValue.hi = N3.frac (748748130265) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((390593309975 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1808429945577 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1808429945577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (592702750305215606003 : Int) * (-1808429945577 : Int) * (1733372924180013030459540766720000 : Int) = (-1071861402477799278503256364498731 : Int) * 788246745369184750625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1071861402477799278503256364498731) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (748748130263 : Int) * (10833580776125081440372129792 : Int) = (6846104448095220121810390625 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.lo) = N3.frac (6846104448095220121810390625) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1071861402477799278503256364498731 : Int) * 10833580776125081440372129792 + (6846104448095220121810390625 : Int) * 1733372924180013030459540766720000) * (1733372924180013030459540766720000 : Int) = (23515309217435940986406135501269 : Int) * 1733372924180013030459540766720000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.lo)) = N3.frac (23515309217435940986406135501269) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((390593310343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1808429945209 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1808429945209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (788246745369184750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (592702750305215606003 : Int) * (-1808429945209 : Int) * (1733372924180013030459540766720000 : Int) = (-1071861402259684666390937021489627 : Int) * 788246745369184750625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1071861402259684666390937021489627) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (748748130265 : Int) * (10833580776125081440372129792 : Int) = (6846104448113506923930859375 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.hi) = N3.frac (6846104448113506923930859375) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1071861402259684666390937021489627 : Int) * 10833580776125081440372129792 + (6846104448113506923930859375 : Int) * 1733372924180013030459540766720000) * (1733372924180013030459540766720000 : Int) = (23515309438476441438000478510373 : Int) * 1733372924180013030459540766720000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.hi)) = N3.frac (23515309438476441438000478510373) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1733372924180013030459540766720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (14916210790 : Int) * 1733372924180013030459540766720000 ≤ (23515309217435940986406135501269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571205927688484490240162994847744 rfl
  have hInt80 : (23515309217435940986406135501269 : Int) * 1099511627776 < ((14916210790 : Int)+1) * 1733372924180013030459540766720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162166996491528540219377771872255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.lo))) = N3.frac (14916210790) 1099511627776 := root129_rdn_cert (14916210790 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1733372924180013030459540766720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((14916210931 : Int)-1) * 1733372924180013030459540766720000 < (23515309438476441438000478510373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935596998440819402277680681320447 rfl
  have hInt84 : (23515309438476441438000478510373 : Int) * 1099511627776 ≤ (14916210931 : Int) * 1733372924180013030459540766720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797775925739193628181860085399552 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.hi))) = N3.frac (14916210931) 1099511627776 := root129_rup_cert (14916210931 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P07.g.lo = N3.frac (7458105395) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14916210790 : Int) * 549755813888 = (7458105395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.lo))) = q11EdgeS004G030082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P07.g.hi = N3.frac (14916210931) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14916210931 : Int) * 1099511627776 = (14916210931 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P07AtanValue.hi))) = q11EdgeS004G030082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P07.l.lo = N3.frac (390593309975) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (390593309975 : Int) * 2199023255552 = (390593309975 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.lo) = q11EdgeS004G030082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P07.l.hi = N3.frac (390593310343) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (390593310343 : Int) * 2199023255552 = (390593310343 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P07LogValue.hi) = q11EdgeS004G030082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P07.a.lo = N3.frac (748748130263) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (748748130263 : Int) * 1099511627776 = (748748130263 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082P07AtanValue.lo = q11EdgeS004G030082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P07.a.hi = N3.frac (748748130265) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (748748130265 : Int) * 1099511627776 = (748748130265 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082P07AtanValue.hi = q11EdgeS004G030082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P07_exact : edge (q11EdgeS004G030082X - pinnedEdge 7) q11EdgeS004G030082Y = q11EdgeS004G030082P07 := by
  rw [q11EdgeS004G030082P07U_exact]
  exact q11EdgeS004G030082P07AtU_exact

end Li2Lean.P0.Q11Data
end
