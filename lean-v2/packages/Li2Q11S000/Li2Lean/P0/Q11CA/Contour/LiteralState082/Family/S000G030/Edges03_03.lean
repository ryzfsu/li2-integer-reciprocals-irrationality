/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082P03U : Rat := ((3561951246176883231 : Rat) / 2001094883672751250)
def q11EdgeS000G030082P03LogArgument : Rat := ((12698980039077601066395199329408999361 : Rat) / 4004380733461261857266301744376562500)
def q11EdgeS000G030082P03AtanArgument : Rat := ((3561951246176883231 : Rat) / 107160435500000000)
theorem q11EdgeS000G030082P03U_exact : q11EdgeS000G030082X - pinnedEdge 3 = q11EdgeS000G030082P03U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (20 : Int) * 8004379534691005000) * (2001094883672751250 : Int) = (3561951246176883231 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 3) = N3.frac (3561951246176883231) (2001094883672751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P03U = N3.frac (3561951246176883231) (2001094883672751250) := rfl
  have hInt9 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3561951246176883231 : Int) * 2001094883672751250 = (3561951246176883231 : Int) * 2001094883672751250 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 3) = q11EdgeS000G030082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P03LogArgument_exact : q11EdgeS000G030082P03U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P03LogArgument := by
  have hBridge1 : q11EdgeS000G030082P03U = N3.frac (3561951246176883231) (2001094883672751250) := rfl
  have hInt2 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3561951246176883231 : Int) * (3561951246176883231 : Int) * (4004380733461261857266301744376562500 : Int) = (12687496680141051406145199329408999361 : Int) * 2001094883672751250 * 2001094883672751250 := rfl
  have hBridge6 : (q11EdgeS000G030082P03U * q11EdgeS000G030082P03U) = N3.frac (12687496680141051406145199329408999361) (4004380733461261857266301744376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03U ^ 2) = (q11EdgeS000G030082P03U * q11EdgeS000G030082P03U) := pow_two q11EdgeS000G030082P03U
  have hBridge8 : (q11EdgeS000G030082P03U ^ 2) = N3.frac (12687496680141051406145199329408999361) (4004380733461261857266301744376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12687496680141051406145199329408999361 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 4004380733461261857266301744376562500) * (4004380733461261857266301744376562500 : Int) = (12698980039077601066395199329408999361 : Int) * 4004380733461261857266301744376562500 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P03U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (12698980039077601066395199329408999361) (4004380733461261857266301744376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P03LogArgument = N3.frac (12698980039077601066395199329408999361) (4004380733461261857266301744376562500) := rfl
  have hInt23 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12698980039077601066395199329408999361 : Int) * 4004380733461261857266301744376562500 = (12698980039077601066395199329408999361 : Int) * 4004380733461261857266301744376562500 := rfl
  have hBridge26 : ((q11EdgeS000G030082P03U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P03AtanArgument_exact : q11EdgeS000G030082P03U / q11EdgeS000G030082Y = q11EdgeS000G030082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P03U = N3.frac (3561951246176883231) (2001094883672751250) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107160435500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3561951246176883231 : Int) * 1600875906938201 * (107160435500000000 : Int) = (3561951246176883231 : Int) * 2001094883672751250 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P03U / q11EdgeS000G030082Y) = N3.frac (3561951246176883231) (107160435500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P03AtanArgument = N3.frac (3561951246176883231) (107160435500000000) := rfl
  have hInt10 : (107160435500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107160435500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561951246176883231 : Int) * 107160435500000000 = (3561951246176883231 : Int) * 107160435500000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P03U / q11EdgeS000G030082Y) = q11EdgeS000G030082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P03LogK : Int := 2
def q11EdgeS000G030082P03LogDown : Rat := ((871712578251 : Rat) / 1099511627776)
def q11EdgeS000G030082P03LogUp : Rat := ((217928144563 : Rat) / 274877906944)
def q11EdgeS000G030082P03LogY : Rat := ((-227799049525 : Rat) / 1971224206027)
theorem q11EdgeS000G030082P03LogK_exact : logRed q11EdgeS000G030082P03LogArgument = q11EdgeS000G030082P03LogK := by
  have hBridge1 : q11EdgeS000G030082P03LogArgument = N3.frac (12698980039077601066395199329408999361) (4004380733461261857266301744376562500) := rfl
  have hInt2 : (4004380733461261857266301744376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-736172175152414909558527147209323259 : Int) * 12698980039077601066395199329408999361 + (2334602121987583130798713105458356191 : Int) * 4004380733461261857266301744376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P03LogArgument.num = (12698980039077601066395199329408999361 : Int) ∧ q11EdgeS000G030082P03LogArgument.den = (4004380733461261857266301744376562500 : Nat) := N3.canonical hInt2 (-736172175152414909558527147209323259) (2334602121987583130798713105458356191) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12698980039077601066395199329408999361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12698980039077601066395199329408999361 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12698980039077601066395199329408999361 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 4004380733461261857266301744376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4004380733461261857266301744376562500 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4004380733461261857266301744376562500 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12698980039077601066395199329408999361 : Int) * 1 * (16017522933845047429065206977506250000 : Int) = (12698980039077601066395199329408999361 : Int) * 4004380733461261857266301744376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P03LogArgument / pow2z (2 : Int)) = N3.frac (12698980039077601066395199329408999361) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16017522933845047429065206977506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16017522933845047429065206977506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12698980039077601066395199329408999361 : Int) * 3 ≤ (4 : Int) * 16017522933845047429065206977506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25973151618147386517075229921798001917 rfl
  have hBridge42 : (q11EdgeS000G030082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16017522933845047429065206977506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16017522933845047429065206977506249999 rfl
  have hInt45 : (2 : Int) * 16017522933845047429065206977506250000 ≤ (12698980039077601066395199329408999361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6061894249542708341055184033214498083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 121 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12698980039077601066395199329408999361 : Int) - (Nat.log2 4004380733461261857266301744376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G030082P03LogDown_exact : rdn (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK) = q11EdgeS000G030082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogArgument = N3.frac (12698980039077601066395199329408999361) (4004380733461261857266301744376562500) := rfl
  have hInt10 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12698980039077601066395199329408999361 : Int) * 1 * (16017522933845047429065206977506250000 : Int) = (12698980039077601066395199329408999361 : Int) * 4004380733461261857266301744376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK) = N3.frac (12698980039077601066395199329408999361) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16017522933845047429065206977506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871712578251 : Int) * 16017522933845047429065206977506250000 ≤ (12698980039077601066395199329408999361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4557234775528458029544365509885101136 rfl
  have hInt18 : (12698980039077601066395199329408999361 : Int) * 1099511627776 < ((871712578251 : Int)+1) * 16017522933845047429065206977506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11460288158316589399520841467621148863 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK)) = N3.frac (871712578251) 1099511627776 := root129_rdn_cert (871712578251 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P03LogDown = N3.frac (871712578251) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871712578251 : Int) * 1099511627776 = (871712578251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK)) = q11EdgeS000G030082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P03LogUp_exact : rup (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK) = q11EdgeS000G030082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogArgument = N3.frac (12698980039077601066395199329408999361) (4004380733461261857266301744376562500) := rfl
  have hInt10 : (4004380733461261857266301744376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12698980039077601066395199329408999361 : Int) * 1 * (16017522933845047429065206977506250000 : Int) = (12698980039077601066395199329408999361 : Int) * 4004380733461261857266301744376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK) = N3.frac (12698980039077601066395199329408999361) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16017522933845047429065206977506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871712578252 : Int)-1) * 16017522933845047429065206977506250000 < (12698980039077601066395199329408999361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4557234775528458029544365509885101135 rfl
  have hInt18 : (12698980039077601066395199329408999361 : Int) * 1099511627776 ≤ (871712578252 : Int) * 16017522933845047429065206977506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11460288158316589399520841467621148864 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK)) = N3.frac (871712578252) 1099511627776 := root129_rup_cert (871712578252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P03LogUp = N3.frac (217928144563) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871712578252 : Int) * 274877906944 = (217928144563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P03LogArgument / pow2z q11EdgeS000G030082P03LogK)) = q11EdgeS000G030082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P03LogY_exact : logCoordinate q11EdgeS000G030082P03LogDown = q11EdgeS000G030082P03LogY := by
  have hBridge1 : q11EdgeS000G030082P03LogDown = N3.frac (871712578251) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871712578251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227799049525 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P03LogDown - (1 : Rat)) = N3.frac (-227799049525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871712578251 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971224206027 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P03LogDown + (1 : Rat)) = N3.frac (1971224206027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227799049525 : Int) * 1099511627776 * (1971224206027 : Int) = (-227799049525 : Int) * 1099511627776 * (1971224206027 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P03LogDown - (1 : Rat)) / (q11EdgeS000G030082P03LogDown + (1 : Rat))) = N3.frac (-227799049525) (1971224206027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P03LogDown = ((q11EdgeS000G030082P03LogDown - (1 : Rat)) / (q11EdgeS000G030082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P03LogDown = N3.frac (-227799049525) (1971224206027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt23 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227799049525 : Int) * 1971224206027 = (-227799049525 : Int) * 1971224206027 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P03LogDown = q11EdgeS000G030082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P03LogH0 : Rat := ((616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132 : Rat) / 613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757)
def q11EdgeS000G030082P03LogH1 : Rat := ((53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111 : Rat) / 157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333)
def q11EdgeS000G030082P03LogH2 : Rat := ((41050227898007492455918069824473295372928097131551711819767414435906268806752 : Rat) / 203291574763288620630813519562220484029248763634998616011630566620348197174385)
def q11EdgeS000G030082P03LogH3 : Rat := ((1510482817333676023854575767112400101802831214388159 : Rat) / 10463508433676660223213830149320693894612321167144613)
def q11EdgeS000G030082P03LogH4 : Rat := ((43210005237374982598902644 : Rat) / 384686762172250877769348171)
def q11EdgeS000G030082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P03LogP1 : Rat := ((51892406964493402725625 : Rat) / 3885724870426776543124729)
def q11EdgeS000G030082P03LogP2 : Rat := ((2692821900568603407366802108754654179031640625 : Rat) / 15098857768653189355286912192381953671879251323441)
def q11EdgeS000G030082P03LogP3 : Rat := ((139737009947206556681558412309244344251992754791433820707490478515625 : Rat) / 58670007146692242606295388041044872735713928898989499570456151982784472489)
def q11EdgeS000G030082P03LogP4 : Rat := ((7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625 : Rat) / 227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481)
def q11EdgeS000G030082P03LogP5 : Rat := ((376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625 : Rat) / 885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649)
def q11EdgeS000G030082P03LogP6 : Rat := ((19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625 : Rat) / 3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121)
theorem q11EdgeS000G030082P03LogH6_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 6 0 = q11EdgeS000G030082P03LogH6 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P03LogH5_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 5 1 = q11EdgeS000G030082P03LogH5 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51892406964493402725625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3885724870426776543124729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH6)) = q11EdgeS000G030082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 5 0 q11EdgeS000G030082P03LogH6 q11EdgeS000G030082P03LogH5 q11EdgeS000G030082P03LogH6_exact hBridge32
theorem q11EdgeS000G030082P03LogH4_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 4 2 = q11EdgeS000G030082P03LogH4 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH4 = N3.frac (43210005237374982598902644) (384686762172250877769348171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42742973574694541974372019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51892406964493402725625 : Int) * (1 : Int) * (42742973574694541974372019 : Int) = (51892406964493402725625 : Int) * 3885724870426776543124729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH5) = N3.frac (51892406964493402725625) (42742973574694541974372019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42742973574694541974372019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384686762172250877769348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42742973574694541974372019 + (51892406964493402725625 : Int) * 9) * (384686762172250877769348171 : Int) = (43210005237374982598902644 : Int) * 9 * 42742973574694541974372019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH5)) = N3.frac (43210005237374982598902644) (384686762172250877769348171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384686762172250877769348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384686762172250877769348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43210005237374982598902644 : Int) * 384686762172250877769348171 = (43210005237374982598902644 : Int) * 384686762172250877769348171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH5)) = q11EdgeS000G030082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 4 1 q11EdgeS000G030082P03LogH5 q11EdgeS000G030082P03LogH4 q11EdgeS000G030082P03LogH5_exact hBridge32
theorem q11EdgeS000G030082P03LogH3_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 3 3 = q11EdgeS000G030082P03LogH3 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH3 = N3.frac (1510482817333676023854575767112400101802831214388159) (10463508433676660223213830149320693894612321167144613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P03LogH4 = N3.frac (43210005237374982598902644) (384686762172250877769348171) := rfl
  have hInt19 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384686762172250877769348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1494786919096665746173404307045813413516045881020659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51892406964493402725625 : Int) * (43210005237374982598902644 : Int) * (1494786919096665746173404307045813413516045881020659 : Int) = (2242271176715753954453065723798098326683619052500 : Int) * 3885724870426776543124729 * 384686762172250877769348171 := rfl
  have hBridge23 : ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH4) = N3.frac (2242271176715753954453065723798098326683619052500) (1494786919096665746173404307045813413516045881020659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1494786919096665746173404307045813413516045881020659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10463508433676660223213830149320693894612321167144613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1494786919096665746173404307045813413516045881020659 + (2242271176715753954453065723798098326683619052500 : Int) * 7) * (10463508433676660223213830149320693894612321167144613 : Int) = (1510482817333676023854575767112400101802831214388159 : Int) * 7 * 1494786919096665746173404307045813413516045881020659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH4)) = N3.frac (1510482817333676023854575767112400101802831214388159) (10463508433676660223213830149320693894612321167144613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10463508433676660223213830149320693894612321167144613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10463508433676660223213830149320693894612321167144613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1510482817333676023854575767112400101802831214388159 : Int) * 10463508433676660223213830149320693894612321167144613 = (1510482817333676023854575767112400101802831214388159 : Int) * 10463508433676660223213830149320693894612321167144613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH4)) = q11EdgeS000G030082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 3 2 q11EdgeS000G030082P03LogH4 q11EdgeS000G030082P03LogH3 q11EdgeS000G030082P03LogH4_exact hBridge32
theorem q11EdgeS000G030082P03LogH2_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 2 4 = q11EdgeS000G030082P03LogH2 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH2 = N3.frac (41050227898007492455918069824473295372928097131551711819767414435906268806752) (203291574763288620630813519562220484029248763634998616011630566620348197174385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P03LogH3 = N3.frac (1510482817333676023854575767112400101802831214388159) (10463508433676660223213830149320693894612321167144613) := rfl
  have hInt19 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10463508433676660223213830149320693894612321167144613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40658314952657724126162703912444096805849752726999723202326113324069639434877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51892406964493402725625 : Int) * (1510482817333676023854575767112400101802831214388159 : Int) * (40658314952657724126162703912444096805849752726999723202326113324069639434877 : Int) = (78382589069953665951073182405839713415668880910397723488260222367325874375 : Int) * 3885724870426776543124729 * 10463508433676660223213830149320693894612321167144613 := rfl
  have hBridge23 : ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH3) = N3.frac (78382589069953665951073182405839713415668880910397723488260222367325874375) (40658314952657724126162703912444096805849752726999723202326113324069639434877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40658314952657724126162703912444096805849752726999723202326113324069639434877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203291574763288620630813519562220484029248763634998616011630566620348197174385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40658314952657724126162703912444096805849752726999723202326113324069639434877 + (78382589069953665951073182405839713415668880910397723488260222367325874375 : Int) * 5) * (203291574763288620630813519562220484029248763634998616011630566620348197174385 : Int) = (41050227898007492455918069824473295372928097131551711819767414435906268806752 : Int) * 5 * 40658314952657724126162703912444096805849752726999723202326113324069639434877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH3)) = N3.frac (41050227898007492455918069824473295372928097131551711819767414435906268806752) (203291574763288620630813519562220484029248763634998616011630566620348197174385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203291574763288620630813519562220484029248763634998616011630566620348197174385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203291574763288620630813519562220484029248763634998616011630566620348197174385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41050227898007492455918069824473295372928097131551711819767414435906268806752 : Int) * 203291574763288620630813519562220484029248763634998616011630566620348197174385 = (41050227898007492455918069824473295372928097131551711819767414435906268806752 : Int) * 203291574763288620630813519562220484029248763634998616011630566620348197174385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH3)) = q11EdgeS000G030082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 2 3 q11EdgeS000G030082P03LogH3 q11EdgeS000G030082P03LogH2 q11EdgeS000G030082P03LogH3_exact hBridge32
theorem q11EdgeS000G030082P03LogH1_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 1 5 = q11EdgeS000G030082P03LogH1 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH1 = N3.frac (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111) (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P03LogH2 = N3.frac (41050227898007492455918069824473295372928097131551711819767414435906268806752) (203291574763288620630813519562220484029248763634998616011630566620348197174385) := rfl
  have hInt19 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203291574763288620630813519562220484029248763634998616011630566620348197174385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51892406964493402725625 : Int) * (41050227898007492455918069824473295372928097131551711819767414435906268806752 : Int) * (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) = (426039026413721075515212924171471578251049430785526179704814409706320873222997715983440670640684000 : Int) * 3885724870426776543124729 * 203291574763288620630813519562220484029248763634998616011630566620348197174385 := rfl
  have hBridge23 : ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH2) = N3.frac (426039026413721075515212924171471578251049430785526179704814409706320873222997715983440670640684000) (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 + (426039026413721075515212924171471578251049430785526179704814409706320873222997715983440670640684000 : Int) * 3) * (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) = (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111 : Int) * 3 * 157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH2)) = N3.frac (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111) (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111 : Int) * 157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 = (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111 : Int) * 157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH2)) = q11EdgeS000G030082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 1 4 q11EdgeS000G030082P03LogH2 q11EdgeS000G030082P03LogH1 q11EdgeS000G030082P03LogH2_exact hBridge32
theorem q11EdgeS000G030082P03LogH0_exact : hsum (q11EdgeS000G030082P03LogY ^ 2) 0 6 = q11EdgeS000G030082P03LogH0 := by
  have hBridge1 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt2 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge6 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge8 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P03LogH0 = N3.frac (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132) (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P03LogH1 = N3.frac (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111) (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333) := rfl
  have hInt19 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51892406964493402725625 : Int) * (53088380893476056521982272720695401360582902719620954288746554020342102287359636879003827919735275111 : Int) * (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) = (2754883866410295409460429767084583883575010491563707885414312550689133789417444644916055257145439180236918131472226624419375 : Int) * 3885724870426776543124729 * 157987025601187006339401179389571789346995559866506284327125218831907344242409917489061161747283773333 := rfl
  have hBridge23 : ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH1) = N3.frac (2754883866410295409460429767084583883575010491563707885414312550689133789417444644916055257145439180236918131472226624419375) (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 + (2754883866410295409460429767084583883575010491563707885414312550689133789417444644916055257145439180236918131472226624419375 : Int) * 1) * (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) = (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132 : Int) * 1 * 613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH1)) = N3.frac (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132) (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132 : Int) * 613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 = (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132 : Int) * 613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P03LogY ^ 2) * q11EdgeS000G030082P03LogH1)) = q11EdgeS000G030082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 0 5 q11EdgeS000G030082P03LogH1 q11EdgeS000G030082P03LogH0 q11EdgeS000G030082P03LogH1_exact hBridge32
theorem q11EdgeS000G030082P03LogP0_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P03LogP0 := by
  have hBridge1 : q11EdgeS000G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P03LogP1_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P03LogP1 := by
  have hBridge1 : q11EdgeS000G030082P03LogP1 = N3.frac (51892406964493402725625) (3885724870426776543124729) := rfl
  have hBridge2 : q11EdgeS000G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt4 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge8 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge10 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51892406964493402725625 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1 * 3885724870426776543124729 := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogP0 * (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51892406964493402725625 : Int) * 3885724870426776543124729 = (51892406964493402725625 : Int) * 3885724870426776543124729 := rfl
  have hBridge19 : (q11EdgeS000G030082P03LogP0 * (q11EdgeS000G030082P03LogY ^ 2)) = q11EdgeS000G030082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 0 q11EdgeS000G030082P03LogP0 q11EdgeS000G030082P03LogP1 q11EdgeS000G030082P03LogP0_exact hBridge19
theorem q11EdgeS000G030082P03LogP2_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P03LogP2 := by
  have hBridge1 : q11EdgeS000G030082P03LogP2 = N3.frac (2692821900568603407366802108754654179031640625) (15098857768653189355286912192381953671879251323441) := rfl
  have hBridge2 : q11EdgeS000G030082P03LogP1 = N3.frac (51892406964493402725625) (3885724870426776543124729) := rfl
  have hBridge3 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt4 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge8 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge10 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge9.trans hBridge8
  have hInt11 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15098857768653189355286912192381953671879251323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51892406964493402725625 : Int) * (51892406964493402725625 : Int) * (15098857768653189355286912192381953671879251323441 : Int) = (2692821900568603407366802108754654179031640625 : Int) * 3885724870426776543124729 * 3885724870426776543124729 := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogP1 * (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (2692821900568603407366802108754654179031640625) (15098857768653189355286912192381953671879251323441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15098857768653189355286912192381953671879251323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15098857768653189355286912192381953671879251323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2692821900568603407366802108754654179031640625 : Int) * 15098857768653189355286912192381953671879251323441 = (2692821900568603407366802108754654179031640625 : Int) * 15098857768653189355286912192381953671879251323441 := rfl
  have hBridge19 : (q11EdgeS000G030082P03LogP1 * (q11EdgeS000G030082P03LogY ^ 2)) = q11EdgeS000G030082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 1 q11EdgeS000G030082P03LogP1 q11EdgeS000G030082P03LogP2 q11EdgeS000G030082P03LogP1_exact hBridge19
theorem q11EdgeS000G030082P03LogP3_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P03LogP3 := by
  have hBridge1 : q11EdgeS000G030082P03LogP3 = N3.frac (139737009947206556681558412309244344251992754791433820707490478515625) (58670007146692242606295388041044872735713928898989499570456151982784472489) := rfl
  have hBridge2 : q11EdgeS000G030082P03LogP2 = N3.frac (2692821900568603407366802108754654179031640625) (15098857768653189355286912192381953671879251323441) := rfl
  have hBridge3 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt4 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge8 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge10 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge9.trans hBridge8
  have hInt11 : (15098857768653189355286912192381953671879251323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58670007146692242606295388041044872735713928898989499570456151982784472489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2692821900568603407366802108754654179031640625 : Int) * (51892406964493402725625 : Int) * (58670007146692242606295388041044872735713928898989499570456151982784472489 : Int) = (139737009947206556681558412309244344251992754791433820707490478515625 : Int) * 15098857768653189355286912192381953671879251323441 * 3885724870426776543124729 := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogP2 * (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (139737009947206556681558412309244344251992754791433820707490478515625) (58670007146692242606295388041044872735713928898989499570456151982784472489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58670007146692242606295388041044872735713928898989499570456151982784472489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58670007146692242606295388041044872735713928898989499570456151982784472489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139737009947206556681558412309244344251992754791433820707490478515625 : Int) * 58670007146692242606295388041044872735713928898989499570456151982784472489 = (139737009947206556681558412309244344251992754791433820707490478515625 : Int) * 58670007146692242606295388041044872735713928898989499570456151982784472489 := rfl
  have hBridge19 : (q11EdgeS000G030082P03LogP2 * (q11EdgeS000G030082P03LogY ^ 2)) = q11EdgeS000G030082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 2 q11EdgeS000G030082P03LogP2 q11EdgeS000G030082P03LogP3 q11EdgeS000G030082P03LogP2_exact hBridge19
theorem q11EdgeS000G030082P03LogP4_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P03LogP4 := by
  have hBridge1 : q11EdgeS000G030082P03LogP4 = N3.frac (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625) (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481) := rfl
  have hBridge2 : q11EdgeS000G030082P03LogP3 = N3.frac (139737009947206556681558412309244344251992754791433820707490478515625) (58670007146692242606295388041044872735713928898989499570456151982784472489) := rfl
  have hBridge3 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt4 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge8 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge10 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge9.trans hBridge8
  have hInt11 : (58670007146692242606295388041044872735713928898989499570456151982784472489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139737009947206556681558412309244344251992754791433820707490478515625 : Int) * (51892406964493402725625 : Int) * (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 : Int) = (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625 : Int) * 58670007146692242606295388041044872735713928898989499570456151982784472489 * 3885724870426776543124729 := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogP3 * (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625) (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625 : Int) * 227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 = (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625 : Int) * 227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 := rfl
  have hBridge19 : (q11EdgeS000G030082P03LogP3 * (q11EdgeS000G030082P03LogY ^ 2)) = q11EdgeS000G030082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 3 q11EdgeS000G030082P03LogP3 q11EdgeS000G030082P03LogP4 q11EdgeS000G030082P03LogP3_exact hBridge19
theorem q11EdgeS000G030082P03LogP5_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P03LogP5 := by
  have hBridge1 : q11EdgeS000G030082P03LogP5 = N3.frac (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625) (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649) := rfl
  have hBridge2 : q11EdgeS000G030082P03LogP4 = N3.frac (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625) (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481) := rfl
  have hBridge3 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt4 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge8 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge10 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge9.trans hBridge8
  have hInt11 : (227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7251289788181905415867201937710566507045750909454593792278352039826794500765844879150390625 : Int) * (51892406964493402725625 : Int) * (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 : Int) = (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625 : Int) * 227975505918018768166524068383220475248189841077209645493687184461626759368556879493594749996080481 * 3885724870426776543124729 := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogP4 * (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625) (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625 : Int) * 885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 = (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625 : Int) * 885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 := rfl
  have hBridge19 : (q11EdgeS000G030082P03LogP4 * (q11EdgeS000G030082P03LogY ^ 2)) = q11EdgeS000G030082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 4 q11EdgeS000G030082P03LogP4 q11EdgeS000G030082P03LogP5 q11EdgeS000G030082P03LogP4_exact hBridge19
theorem q11EdgeS000G030082P03LogP6_exact : (q11EdgeS000G030082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P03LogP6 := by
  have hBridge1 : q11EdgeS000G030082P03LogP6 = N3.frac (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625) (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121) := rfl
  have hBridge2 : q11EdgeS000G030082P03LogP5 = N3.frac (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625) (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649) := rfl
  have hBridge3 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hInt4 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge8 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge10 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge9.trans hBridge8
  have hInt11 : (885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376286880705810599646922186977140922185714754547330105613516043977238900280472251099752097885349063968658447265625 : Int) * (51892406964493402725625 : Int) * (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 : Int) = (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625 : Int) * 885850093193772306924230122135136644530639502113671343738586119940591286316625456008173937759627016611895540803218305314649 * 3885724870426776543124729 := rfl
  have hBridge15 : (q11EdgeS000G030082P03LogP5 * (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625) (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625 : Int) * 3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 = (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625 : Int) * 3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 := rfl
  have hBridge19 : (q11EdgeS000G030082P03LogP5 * (q11EdgeS000G030082P03LogY ^ 2)) = q11EdgeS000G030082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03LogY ^ 2) 5 q11EdgeS000G030082P03LogP5 q11EdgeS000G030082P03LogP6 q11EdgeS000G030082P03LogP5_exact hBridge19
def q11EdgeS000G030082P03LogPositive : QI := ⟨((1268982360089 : Rat) / 1099511627776), ((634491180047 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082P03LogPositive_exact : logPos q11EdgeS000G030082P03LogArgument q11EdgeS000G030082P03LogK = q11EdgeS000G030082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P03LogArgument q11EdgeS000G030082P03LogK q11EdgeS000G030082P03LogDown q11EdgeS000G030082P03LogUp q11EdgeS000G030082P03LogY q11EdgeS000G030082P03LogH0 q11EdgeS000G030082P03LogP6 q11EdgeS000G030082P03LogPositive
    q11EdgeS000G030082P03LogDown_exact q11EdgeS000G030082P03LogUp_exact q11EdgeS000G030082P03LogY_exact q11EdgeS000G030082P03LogH0_exact q11EdgeS000G030082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03LogDown = N3.frac (871712578251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P03LogUp = N3.frac (217928144563) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G030082P03LogY = N3.frac (-227799049525) (1971224206027) := rfl
  have hBridge7 : q11EdgeS000G030082P03LogH0 = N3.frac (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132) (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757) := rfl
  have hBridge8 : q11EdgeS000G030082P03LogP6 = N3.frac (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625) (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871712578251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871712578250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971224206027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971224206026 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227799049525 : Int) * 1 < (0 : Int) * 1971224206027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227799049524 rfl
  have hBridge16 : q11EdgeS000G030082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082P03LogY) = N3.frac (227799049525) (1971224206027) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227799049525) (1971224206027))
  have hInt18 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227799049525 : Int) * (616648998449694504107951904406734278543308185456337949096254493669518895206838885658580594124566961692280527908102512207471132 : Int) * (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) = (-140472055737383606562407651818267727661402206196106213191314606395426533792145976432834813002186153325718589787130988827126633473475812300 : Int) * 1971224206027 * 613894114583284208698491474639649694659733174964774241210840181118829761417421441013664538867421522512043609776630285583051757 := rfl
  have hBridge22 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0) = N3.frac (-140472055737383606562407651818267727661402206196106213191314606395426533792145976432834813002186153325718589787130988827126633473475812300) (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140472055737383606562407651818267727661402206196106213191314606395426533792145976432834813002186153325718589787130988827126633473475812300 : Int) * (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) = (-280944111474767213124815303636535455322804412392212426382629212790853067584291952865669626004372306651437179574261977654253266946951624600 : Int) * 1 * 1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) = N3.frac (-280944111474767213124815303636535455322804412392212426382629212790853067584291952865669626004372306651437179574261977654253266946951624600) (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6785288309967992546308630091876036324931236697402027523053911783261548002532630751767391721609956611523167385159245131121257113477872651439382131428610201014267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227799049525 : Int) * (19526431948985704168940137010299504768936173640765581132478105990186530095344116835037695008634094529516536113540824065268039703369140625 : Int) * (6785288309967992546308630091876036324931236697402027523053911783261548002532630751767391721609956611523167385159245131121257113477872651439382131428610201014267 : Int) = (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * 1971224206027 * 3442169738592918822632711361735861881032709085256709950198318848468013076755001251590255019330368209774939950943014014736482865145979043481997855121 := rfl
  have hBridge32 : ((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) = N3.frac (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125) (6785288309967992546308630091876036324931236697402027523053911783261548002532630751767391721609956611523167385159245131121257113477872651439382131428610201014267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971224206027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227799049525 : Int) * (-227799049525 : Int) * (3885724870426776543124729 : Int) = (51892406964493402725625 : Int) * 1971224206027 * 1971224206027 := rfl
  have hBridge37 : (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) = N3.frac (51892406964493402725625) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082P03LogY ^ 2) = (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogY) := pow_two q11EdgeS000G030082P03LogY
  have hBridge39 : (q11EdgeS000G030082P03LogY ^ 2) = N3.frac (51892406964493402725625) (3885724870426776543124729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3885724870426776543124729 - (51892406964493402725625 : Int) * 1) * (3885724870426776543124729 : Int) = (3833832463462283140399104 : Int) * 1 * 3885724870426776543124729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2)) = N3.frac (3833832463462283140399104) (3885724870426776543124729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6785288309967992546308630091876036324931236697402027523053911783261548002532630751767391721609956611523167385159245131121257113477872651439382131428610201014267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3885724870426776543124729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6694673314286734657311114367995755208201057562274637246551086027113134717662201322906143083407983173060641491906518562864387082115668518934125695823722307387392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3833832463462283140399104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * 3885724870426776543124729 * (6694673314286734657311114367995755208201057562274637246551086027113134717662201322906143083407983173060641491906518562864387082115668518934125695823722307387392 : Int) = (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * 6785288309967992546308630091876036324931236697402027523053911783261548002532630751767391721609956611523167385159245131121257113477872651439382131428610201014267 * (3833832463462283140399104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))) = N3.frac (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125) (6694673314286734657311114367995755208201057562274637246551086027113134717662201322906143083407983173060641491906518562864387082115668518934125695823722307387392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6694673314286734657311114367995755208201057562274637246551086027113134717662201322906143083407983173060641491906518562864387082115668518934125695823722307387392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * (3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 : Int) = (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * 1 * 6694673314286734657311114367995755208201057562274637246551086027113134717662201322906143083407983173060641491906518562864387082115668518934125695823722307387392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2)))) = N3.frac (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125) (3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G030082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G030082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217928144563 : Int) * 1099511627776 - (871712578251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082P03LogUp - q11EdgeS000G030082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871712578251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871712578251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871712578251 : Int) = (1 : Int) * 1099511627776 * (871712578251 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082P03LogUp - q11EdgeS000G030082P03LogDown) / q11EdgeS000G030082P03LogDown) = N3.frac (1) (871712578251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-280944111474767213124815303636535455322804412392212426382629212790853067584291952865669626004372306651437179574261977654253266946951624600 : Int) * 3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 - (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * 1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439) * (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 : Int) = (-59838480833149674635124364474560960711469019255423694300836100352180725724764739633790722633167667839424985773184317531668470118871444796637050344431591139799425 : Int) * 1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 * 3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) = N3.frac (-59838480833149674635124364474560960711469019255423694300836100352180725724764739633790722633167667839424985773184317531668470118871444796637050344431591139799425) (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59838480833149674635124364474560960711469019255423694300836100352180725724764739633790722633167667839424985773184317531668470118871444796637050344431591139799425 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592) * (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 : Int) = (141845632540973397183066315901913175974508122578440030513877301946382763616379070119926018791461960639045853759243442945116254419189157240985696308215195269581467114878862700939 : Int) * 257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogK : Rat) * L2.lo)) = N3.frac (141845632540973397183066315901913175974508122578440030513877301946382763616379070119926018791461960639045853759243442945116254419189157240985696308215195269581467114878862700939) (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28638324733337698256275322574204063946193412905285948221357423560428409625554972325765167634578594684759410826488996074475433629050359775440426587690367648268288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-280944111474767213124815303636535455322804412392212426382629212790853067584291952865669626004372306651437179574261977654253266946951624600 : Int) * 3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 + (4448102638593536697497393237569502321941865100756758175312785652436700533177197442822138140513683402332868984434937204353306008787453174591064453125 : Int) * 1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439) * (28638324733337698256275322574204063946193412905285948221357423560428409625554972325765167634578594684759410826488996074475433629050359775440426587690367648268288 : Int) = (-6648720092496074092086773313682929128098146210871627452813284399242506303809943083520159358552562062865097614358339523118387754377892852364864728393840801557575 : Int) * 1210122938604082576257770824129171875289045509747608977324139819131554072989434418187807094686658072530534671227137049517973464459972339439 * 3347336657143367328655557183997877604100528781137318623275543013556567358831100661453071541703991586530320745953259281432193541057834259467062847911861153693696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) = N3.frac (-6648720092496074092086773313682929128098146210871627452813284399242506303809943083520159358552562062865097614358339523118387754377892852364864728393840801557575) (28638324733337698256275322574204063946193412905285948221357423560428409625554972325765167634578594684759410826488996074475433629050359775440426587690367648268288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28638324733337698256275322574204063946193412905285948221357423560428409625554972325765167634578594684759410826488996074475433629050359775440426587690367648268288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871712578251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6648720092496074092086773313682929128098146210871627452813284399242506303809943083520159358552562062865097614358339523118387754377892852364864728393840801557575 : Int) * 871712578251 + (1 : Int) * 28638324733337698256275322574204063946193412905285948221357423560428409625554972325765167634578594684759410826488996074475433629050359775440426587690367648268288) * (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 : Int) = (-59838480832168990330551259524786295208570554389781105542225351321719975479775631474908728504397219614951476578558927075215588800792203466822191828492898393427583 : Int) * 28638324733337698256275322574204063946193412905285948221357423560428409625554972325765167634578594684759410826488996074475433629050359775440426587690367648268288 * 871712578251 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogUp - q11EdgeS000G030082P03LogDown) / q11EdgeS000G030082P03LogDown)) = N3.frac (-59838480832168990330551259524786295208570554389781105542225351321719975479775631474908728504397219614951476578558927075215588800792203466822191828492898393427583) (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59838480832168990330551259524786295208570554389781105542225351321719975479775631474908728504397219614951476578558927075215588800792203466822191828492898393427583 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592) * (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 : Int) = (141845632541441023900199167881633646437074222065734352484646340367420388601584501954609296637812839224068437821842532167441842031797133801175618794168335157548466969242507595381 : Int) * 257744922600039284306477903167836575515740716147573533992216812043855686629994750931886508711207352162834697438400964670278902661453237978963839289213308834414592 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogUp - q11EdgeS000G030082P03LogDown) / q11EdgeS000G030082P03LogDown)) + ((q11EdgeS000G030082P03LogK : Rat) * L2.hi)) = N3.frac (141845632541441023900199167881633646437074222065734352484646340367420388601584501954609296637812839224068437821842532167441842031797133801175618794168335157548466969242507595381) (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268982360089 : Int) * 122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 ≤ (141845632540973397183066315901913175974508122578440030513877301946382763616379070119926018791461960639045853759243442945116254419189157240985696308215195269581467114878862700939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68417805588424550856527325986033082073304786653698915464454091974601581855289240866151933626313953425272558941194622318769398663563934162310702640699761178672717365051773681664 rfl
  have hInt115 : (141845632540973397183066315901913175974508122578440030513877301946382763616379070119926018791461960639045853759243442945116254419189157240985696308215195269581467114878862700939 : Int) * 1099511627776 < ((1268982360089 : Int)+1) * 122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54484550845462589563660577975070631685040205100629590047886840892379775065904240069844364549119850210722684817198171656239996297532466088583767235214482917327282634948226318335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogK : Rat) * L2.lo))) = N3.frac (1268982360089) 1099511627776 := root129_rdn_cert (1268982360089 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268982360094 : Int)-1) * 122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 < (141845632541441023900199167881633646437074222065734352484646340367420388601584501954609296637812839224068437821842532167441842031797133801175618794168335157548466969242507595381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90969392799165177043494329906197948310063799718890618272454250930948428480136275370700875590499755271411256041888242613029827075253245400334156213873070037198851889406888902655 rfl
  have hInt119 : (141845632541441023900199167881633646437074222065734352484646340367420388601584501954609296637812839224068437821842532167441842031797133801175618794168335157548466969242507595381 : Int) * 1099511627776 ≤ (1268982360094 : Int) * 122902356433887140420187903961103713758344991754328505512340932866981356921193480935996298175433803635995243758392793975009394961096400250894469875914244096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31932963634721963376693574054905765448281192035437887239886681936032928441057205565295422584934048364583987716504551361979567885843154850560313662041174058801148110593111097344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogUp - q11EdgeS000G030082P03LogDown) / q11EdgeS000G030082P03LogDown)) + ((q11EdgeS000G030082P03LogK : Rat) * L2.hi))) = N3.frac (1268982360094) 1099511627776 := root129_rup_cert (1268982360094 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082P03LogPositive.lo = N3.frac (1268982360089) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G030082P03LogPositive.hi = N3.frac (634491180047) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268982360089 : Int) * 1099511627776 = (1268982360089 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogK : Rat) * L2.lo))) = q11EdgeS000G030082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268982360094 : Int) * 549755813888 = (634491180047 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082P03LogY * q11EdgeS000G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P03LogY) * q11EdgeS000G030082P03LogP6) / ((1 : Rat) - (q11EdgeS000G030082P03LogY ^ 2))))) + ((q11EdgeS000G030082P03LogUp - q11EdgeS000G030082P03LogDown) / q11EdgeS000G030082P03LogDown)) + ((q11EdgeS000G030082P03LogK : Rat) * L2.hi))) = q11EdgeS000G030082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082P03LogValue : QI := ⟨((1268982360089 : Rat) / 1099511627776), ((634491180047 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082P03LogValue_exact : logI q11EdgeS000G030082P03LogArgument = q11EdgeS000G030082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P03LogArgument q11EdgeS000G030082P03LogK q11EdgeS000G030082P03LogPositive q11EdgeS000G030082P03LogValue q11EdgeS000G030082P03LogK_exact q11EdgeS000G030082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03LogArgument = N3.frac (12698980039077601066395199329408999361) (4004380733461261857266301744376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4004380733461261857266301744376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4004380733461261857266301744376562499 rfl
  have hInt7 : (0 : Int) * 4004380733461261857266301744376562500 < (12698980039077601066395199329408999361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12698980039077601066395199329408999360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P03LogPositive.lo = N3.frac (1268982360089) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082P03LogPositive.hi = N3.frac (634491180047) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G030082P03LogValue.lo = N3.frac (1268982360089) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082P03LogValue.hi = N3.frac (634491180047) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268982360089 : Int) * 1099511627776 = (1268982360089 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082P03LogPositive.lo = q11EdgeS000G030082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634491180047 : Int) * 549755813888 = (634491180047 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G030082P03LogPositive.hi = q11EdgeS000G030082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P03AtanMagnitude : Rat := ((3561951246176883231 : Rat) / 107160435500000000)
def q11EdgeS000G030082P03AtanReduced : Rat := ((107160435500000000 : Rat) / 3561951246176883231)
def q11EdgeS000G030082P03AtanRatio : Rat := ((107160435500000000 : Rat) / 3561951246176883231)
def q11EdgeS000G030082P03AtanDown : Rat := ((33078539465 : Rat) / 1099511627776)
def q11EdgeS000G030082P03AtanUp : Rat := ((16539269733 : Rat) / 549755813888)
def q11EdgeS000G030082P03AtanIndex : Nat := 0
theorem q11EdgeS000G030082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P03AtanArgument = q11EdgeS000G030082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P03AtanArgument = N3.frac (3561951246176883231) (107160435500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (107160435500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107160435499999999 rfl
  have hInt5 : (0 : Int) * 107160435500000000 ≤ (3561951246176883231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3561951246176883231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P03AtanMagnitude = N3.frac (3561951246176883231) (107160435500000000) := rfl
  have hInt8 : (107160435500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107160435500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3561951246176883231 : Int) * 107160435500000000 = (3561951246176883231 : Int) * 107160435500000000 := rfl
  have hBridge11 : q11EdgeS000G030082P03AtanArgument = q11EdgeS000G030082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P03AtanMagnitude = q11EdgeS000G030082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P03AtanMagnitude = N3.frac (3561951246176883231) (107160435500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (107160435500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107160435499999999 rfl
  have hInt5 : (1 : Int) * 107160435500000000 < (3561951246176883231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3454790810676883230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (107160435500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 107160435500000000 * (3561951246176883231 : Int) = (107160435500000000 : Int) * 1 * (3561951246176883231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P03AtanMagnitude) = N3.frac (107160435500000000) (3561951246176883231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P03AtanReduced = N3.frac (107160435500000000) (3561951246176883231) := rfl
  have hInt14 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (107160435500000000 : Int) * 3561951246176883231 = (107160435500000000 : Int) * 3561951246176883231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P03AtanMagnitude) = q11EdgeS000G030082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P03AtanIndex_exact : atIdx q11EdgeS000G030082P03AtanReduced = q11EdgeS000G030082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P03AtanReduced = N3.frac (107160435500000000) (3561951246176883231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3561951246176883231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3561951246176883230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (107160435500000000 : Int) * 8 < (1 : Int) * 3561951246176883231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2704667762176883230 rfl
  have hBridge13 : q11EdgeS000G030082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P03AtanIndex]
theorem q11EdgeS000G030082P03AtanRatio_exact : (q11EdgeS000G030082P03AtanReduced - (q11EdgeS000G030082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P03AtanReduced * ((q11EdgeS000G030082P03AtanIndex : Rat) / 4)) = q11EdgeS000G030082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P03AtanReduced = N3.frac (107160435500000000) (3561951246176883231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((107160435500000000 : Int) * 1 - (0 : Int) * 3561951246176883231) * (3561951246176883231 : Int) = (107160435500000000 : Int) * 3561951246176883231 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P03AtanReduced - ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (107160435500000000) (3561951246176883231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107160435500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3561951246176883231 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P03AtanReduced * ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P03AtanReduced * ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (107160435500000000 : Int) * 1 * (3561951246176883231 : Int) = (107160435500000000 : Int) * 3561951246176883231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P03AtanReduced - ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P03AtanReduced * ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (107160435500000000) (3561951246176883231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P03AtanRatio = N3.frac (107160435500000000) (3561951246176883231) := rfl
  have hInt35 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3561951246176883231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (107160435500000000 : Int) * 3561951246176883231 = (107160435500000000 : Int) * 3561951246176883231 := rfl
  have hBridge38 : ((q11EdgeS000G030082P03AtanReduced - ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P03AtanReduced * ((q11EdgeS000G030082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P03AtanDown_exact : rdn q11EdgeS000G030082P03AtanRatio = q11EdgeS000G030082P03AtanDown := by
  have hBridge1 : q11EdgeS000G030082P03AtanRatio = N3.frac (107160435500000000) (3561951246176883231) := rfl
  have hInt2 : 0 < (3561951246176883231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33078539465 : Int) * 3561951246176883231 ≤ (107160435500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722094120669788585 rfl
  have hInt4 : (107160435500000000 : Int) * 1099511627776 < ((33078539465 : Int)+1) * 3561951246176883231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839857125507094645 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P03AtanRatio) = N3.frac (33078539465) 1099511627776 := root129_rdn_cert (33078539465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33078539465 : Int) * 1099511627776 = (33078539465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P03AtanRatio) = q11EdgeS000G030082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P03AtanUp_exact : rup q11EdgeS000G030082P03AtanRatio = q11EdgeS000G030082P03AtanUp := by
  have hBridge1 : q11EdgeS000G030082P03AtanRatio = N3.frac (107160435500000000) (3561951246176883231) := rfl
  have hInt2 : 0 < (3561951246176883231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33078539466 : Int)-1) * 3561951246176883231 < (107160435500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722094120669788584 rfl
  have hInt4 : (107160435500000000 : Int) * 1099511627776 ≤ (33078539466 : Int) * 3561951246176883231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839857125507094646 rfl
  have hBridge5 : (rup q11EdgeS000G030082P03AtanRatio) = N3.frac (33078539466) 1099511627776 := root129_rup_cert (33078539466 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P03AtanUp = N3.frac (16539269733) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33078539466 : Int) * 549755813888 = (16539269733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P03AtanRatio) = q11EdgeS000G030082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P03AtanH0 : Rat := ((1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G030082P03AtanH1 : Rat := ((493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G030082P03AtanH2 : Rat := ((1223633988451358064131630607020114829714570841058975570864813196555387035893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G030082P03AtanH3 : Rat := ((144586882363929317136295768339360093521355624272799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G030082P03AtanH4 : Rat := ((13288336307802682859391911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P03AtanP1 : Rat := ((1094189773137562486225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082P03AtanP2 : Rat := ((1197251259638830460170620191466403314750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082P03AtanP3 : Rat := ((1310020084172872823111506962222171731331737888893802190872640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082P03AtanP4 : Rat := ((1433410578706766226861753114929751200402570362525115234584101561749120571705937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082P03AtanP5 : Rat := ((1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082P03AtanP6 : Rat := ((1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082P03AtanH6_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 6 0 = q11EdgeS000G030082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P03AtanH5_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 5 1 = q11EdgeS000G030082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1094189773137562486225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH6)) = q11EdgeS000G030082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P03AtanDown ^ 2) 5 0 q11EdgeS000G030082P03AtanH6 q11EdgeS000G030082P03AtanH5 q11EdgeS000G030082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f98f54d78be67de : q11EdgeS000G030082P03AtanH4 = N3.frac (13288336307802682859391911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanH4_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 4 2 = q11EdgeS000G030082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH4 = N3.frac (13288336307802682859391911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f98f54d78be67de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1094189773137562486225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1094189773137562486225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH5) = N3.frac (-1094189773137562486225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1094189773137562486225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288336307802682859391911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH5)) = N3.frac (13288336307802682859391911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288336307802682859391911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288336307802682859391911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH5)) = q11EdgeS000G030082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P03AtanDown ^ 2) 4 1 q11EdgeS000G030082P03AtanH5 q11EdgeS000G030082P03AtanH4 q11EdgeS000G030082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_de705158cf6151f3 : q11EdgeS000G030082P03AtanH3 = N3.frac (144586882363929317136295768339360093521355624272799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanH3_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 3 3 = q11EdgeS000G030082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH3 = N3.frac (144586882363929317136295768339360093521355624272799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de705158cf6151f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P03AtanH4 = N3.frac (13288336307802682859391911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f98f54d78be67de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1094189773137562486225 : Int) * (13288336307802682859391911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14539961690010252267004299935989346368813925975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH4) = N3.frac (-14539961690010252267004299935989346368813925975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14539961690010252267004299935989346368813925975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144586882363929317136295768339360093521355624272799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH4)) = N3.frac (144586882363929317136295768339360093521355624272799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144586882363929317136295768339360093521355624272799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144586882363929317136295768339360093521355624272799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH4)) = q11EdgeS000G030082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P03AtanDown ^ 2) 3 2 q11EdgeS000G030082P03AtanH4 q11EdgeS000G030082P03AtanH3 q11EdgeS000G030082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_075f3a4d43a6d2b5 : q11EdgeS000G030082P03AtanH2 = N3.frac (1223633988451358064131630607020114829714570841058975570864813196555387035893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanH2_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 2 4 = q11EdgeS000G030082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH2 = N3.frac (1223633988451358064131630607020114829714570841058975570864813196555387035893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_075f3a4d43a6d2b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P03AtanH3 = N3.frac (144586882363929317136295768339360093521355624272799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de705158cf6151f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1094189773137562486225 : Int) * (144586882363929317136295768339360093521355624272799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-158205488012455253918912198945540350775099895165673422691980188079693775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH3) = N3.frac (-158205488012455253918912198945540350775099895165673422691980188079693775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-158205488012455253918912198945540350775099895165673422691980188079693775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223633988451358064131630607020114829714570841058975570864813196555387035893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH3)) = N3.frac (1223633988451358064131630607020114829714570841058975570864813196555387035893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223633988451358064131630607020114829714570841058975570864813196555387035893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223633988451358064131630607020114829714570841058975570864813196555387035893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH3)) = q11EdgeS000G030082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P03AtanDown ^ 2) 2 3 q11EdgeS000G030082P03AtanH3 q11EdgeS000G030082P03AtanH2 q11EdgeS000G030082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2fbb3438fc4952de : q11EdgeS000G030082P03AtanH1 = N3.frac (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanH1_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 1 5 = q11EdgeS000G030082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH1 = N3.frac (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fbb3438fc4952de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P03AtanH2 = N3.frac (1223633988451358064131630607020114829714570841058975570864813196555387035893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_075f3a4d43a6d2b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1094189773137562486225 : Int) * (1223633988451358064131630607020114829714570841058975570864813196555387035893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-267777559245400447082938017758968350784862571586253686300415471321209139883850633772714878614785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH2) = N3.frac (-267777559245400447082938017758968350784862571586253686300415471321209139883850633772714878614785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-267777559245400447082938017758968350784862571586253686300415471321209139883850633772714878614785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH2)) = N3.frac (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH2)) = q11EdgeS000G030082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P03AtanDown ^ 2) 1 4 q11EdgeS000G030082P03AtanH2 q11EdgeS000G030082P03AtanH1 q11EdgeS000G030082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f62ba2ef3fc75d57 : q11EdgeS000G030082P03AtanH0 = N3.frac (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanH0_exact : hsum (-q11EdgeS000G030082P03AtanDown ^ 2) 0 6 = q11EdgeS000G030082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge8 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (-1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P03AtanH0 = N3.frac (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f62ba2ef3fc75d57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P03AtanH1 = N3.frac (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fbb3438fc4952de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1094189773137562486225 : Int) * (493145227738484828586167076107407570122439882092800536171466195935611547515444116421531527203734271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-539594464863044301552341871080794107403327857278697041451516383936720254608548226233505368303391553742177391422997916975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH1) = N3.frac (-539594464863044301552341871080794107403327857278697041451516383936720254608548226233505368303391553742177391422997916975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-539594464863044301552341871080794107403327857278697041451516383936720254608548226233505368303391553742177391422997916975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH1)) = N3.frac (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P03AtanDown ^ 2)) * q11EdgeS000G030082P03AtanH1)) = q11EdgeS000G030082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P03AtanDown ^ 2) 0 5 q11EdgeS000G030082P03AtanH1 q11EdgeS000G030082P03AtanH0 q11EdgeS000G030082P03AtanH1_exact hBridge33
theorem q11EdgeS000G030082P03AtanP0_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f41f2805825cd6d0 : q11EdgeS000G030082P03AtanP1 = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanP1_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP1 = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f41f2805825cd6d0
  have hBridge2 : q11EdgeS000G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge10 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1094189773137562486225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03AtanP0 * (q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1094189773137562486225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1094189773137562486225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P03AtanP0 * (q11EdgeS000G030082P03AtanDown ^ 2)) = q11EdgeS000G030082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03AtanDown ^ 2) 0 q11EdgeS000G030082P03AtanP0 q11EdgeS000G030082P03AtanP1 q11EdgeS000G030082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_749aa809d532c12a : q11EdgeS000G030082P03AtanP2 = N3.frac (1197251259638830460170620191466403314750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanP2_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP2 = N3.frac (1197251259638830460170620191466403314750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_749aa809d532c12a
  have hBridge2 : q11EdgeS000G030082P03AtanP1 = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f41f2805825cd6d0
  have hBridge3 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge10 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1094189773137562486225 : Int) * (1094189773137562486225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1197251259638830460170620191466403314750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03AtanP1 * (q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (1197251259638830460170620191466403314750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1197251259638830460170620191466403314750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1197251259638830460170620191466403314750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P03AtanP1 * (q11EdgeS000G030082P03AtanDown ^ 2)) = q11EdgeS000G030082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03AtanDown ^ 2) 1 q11EdgeS000G030082P03AtanP1 q11EdgeS000G030082P03AtanP2 q11EdgeS000G030082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c3b0564065e9d34e : q11EdgeS000G030082P03AtanP3 = N3.frac (1310020084172872823111506962222171731331737888893802190872640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanP3_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP3 = N3.frac (1310020084172872823111506962222171731331737888893802190872640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3b0564065e9d34e
  have hBridge2 : q11EdgeS000G030082P03AtanP2 = N3.frac (1197251259638830460170620191466403314750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_749aa809d532c12a
  have hBridge3 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge10 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1197251259638830460170620191466403314750625 : Int) * (1094189773137562486225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1310020084172872823111506962222171731331737888893802190872640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03AtanP2 * (q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (1310020084172872823111506962222171731331737888893802190872640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1310020084172872823111506962222171731331737888893802190872640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1310020084172872823111506962222171731331737888893802190872640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P03AtanP2 * (q11EdgeS000G030082P03AtanDown ^ 2)) = q11EdgeS000G030082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03AtanDown ^ 2) 2 q11EdgeS000G030082P03AtanP2 q11EdgeS000G030082P03AtanP3 q11EdgeS000G030082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e6759062277c14d : q11EdgeS000G030082P03AtanP4 = N3.frac (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanP4_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP4 = N3.frac (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e6759062277c14d
  have hBridge2 : q11EdgeS000G030082P03AtanP3 = N3.frac (1310020084172872823111506962222171731331737888893802190872640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3b0564065e9d34e
  have hBridge3 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge10 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1310020084172872823111506962222171731331737888893802190872640625 : Int) * (1094189773137562486225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03AtanP3 * (q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P03AtanP3 * (q11EdgeS000G030082P03AtanDown ^ 2)) = q11EdgeS000G030082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03AtanDown ^ 2) 3 q11EdgeS000G030082P03AtanP3 q11EdgeS000G030082P03AtanP4 q11EdgeS000G030082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d89e887e6b791d6 : q11EdgeS000G030082P03AtanP5 = N3.frac (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanP5_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP5 = N3.frac (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d89e887e6b791d6
  have hBridge2 : q11EdgeS000G030082P03AtanP4 = N3.frac (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e6759062277c14d
  have hBridge3 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge10 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1433410578706766226861753114929751200402570362525115234584101561749120571705937890625 : Int) * (1094189773137562486225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03AtanP4 * (q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P03AtanP4 * (q11EdgeS000G030082P03AtanDown ^ 2)) = q11EdgeS000G030082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03AtanDown ^ 2) 4 q11EdgeS000G030082P03AtanP4 q11EdgeS000G030082P03AtanP5 q11EdgeS000G030082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ab6b890a1123b32 : q11EdgeS000G030082P03AtanP6 = N3.frac (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanP6_exact : (q11EdgeS000G030082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P03AtanP6 = N3.frac (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ab6b890a1123b32
  have hBridge2 : q11EdgeS000G030082P03AtanP5 = N3.frac (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d89e887e6b791d6
  have hBridge3 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33078539465 : Int) * (33078539465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1094189773137562486225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P03AtanDown ^ 2) = (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanDown) := pow_two q11EdgeS000G030082P03AtanDown
  have hBridge10 : (q11EdgeS000G030082P03AtanDown ^ 2) = N3.frac (1094189773137562486225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1568423195928138694322046950603992514766840714935939345277874257933228835996664788846229783954807119140625 : Int) * (1094189773137562486225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P03AtanP5 * (q11EdgeS000G030082P03AtanDown ^ 2)) = N3.frac (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P03AtanP5 * (q11EdgeS000G030082P03AtanDown ^ 2)) = q11EdgeS000G030082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P03AtanDown ^ 2) 5 q11EdgeS000G030082P03AtanP5 q11EdgeS000G030082P03AtanP6 q11EdgeS000G030082P03AtanP5_exact hBridge19
def q11EdgeS000G030082P03AtanSeries : QI := ⟨((930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Rat) / (9009 * 2 ^ 520)), ((930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G030082P03AtanShifted : QI := ⟨((930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Rat) / (9009 * 2 ^ 520)), ((930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G030082P03AtanPositive : QI := ⟨((4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G030082P03AtanValue : QI := ⟨((847020130505 : Rat) / 549755813888), ((423510065253 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dbc60880e71a5a15 : q11EdgeS000G030082P03AtanSeries.lo = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c66a5fce63e39e2 : q11EdgeS000G030082P03AtanSeries.hi = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanSeries_exact : atser q11EdgeS000G030082P03AtanRatio = q11EdgeS000G030082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P03AtanRatio q11EdgeS000G030082P03AtanDown q11EdgeS000G030082P03AtanUp q11EdgeS000G030082P03AtanH0 q11EdgeS000G030082P03AtanP6 q11EdgeS000G030082P03AtanSeries
    q11EdgeS000G030082P03AtanDown_exact q11EdgeS000G030082P03AtanUp_exact q11EdgeS000G030082P03AtanH0_exact q11EdgeS000G030082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03AtanDown = N3.frac (33078539465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P03AtanUp = N3.frac (16539269733) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G030082P03AtanH0 = N3.frac (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f62ba2ef3fc75d57
  have hBridge7 : q11EdgeS000G030082P03AtanP6 = N3.frac (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ab6b890a1123b32
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33078539465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33078539465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (33078539465 : Int) * (1788959571049364608329999644327006434803082786573373197350195417698732081803062399652110724454832125631338720785691014992593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (59176169772245878659818160978306845718942723459329497426721672549809668648384207944749946869428905077646075916292096046728394233182745 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanH0) = N3.frac (59176169772245878659818160978306845718942723459329497426721672549809668648384207944749946869428905077646075916292096046728394233182745) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33078539465 : Int) * (1716152620936300796537591997004290851982693565545529816686510164152726205620466762786313083372951462249732304177439160400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) = N3.frac (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) / (13 : Rat)) = N3.frac (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((59176169772245878659818160978306845718942723459329497426721672549809668648384207944749946869428905077646075916292096046728394233182745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanH0) - ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) / (13 : Rat))) = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((59176169772245878659818160978306845718942723459329497426721672549809668648384207944749946869428905077646075916292096046728394233182745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56767822199604611149379672228974596721648002604899372295598941998049582079956314624547850690198010257557227709418805629940786490478515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (930014794066368305367923469336139771999583033840113157427051349570340346470122314146557303387884883603681951859251910342706473046903215368025258231292557058685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanH0) + ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) / (13 : Rat))) = N3.frac (930014794066368305367923469336139771999583033840113157427051349570340346470122314146557303387884883603681951859251910342706473046903215368025258231292557058685) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16539269733 : Int) * 1099511627776 - (33078539465 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G030082P03AtanUp - q11EdgeS000G030082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((930014794066368305367923469336139771999583033840113157427051349570340346470122314146557303387884883603681951859251910342706473046903215368025258231292557058685 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanH0) + ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P03AtanUp - q11EdgeS000G030082P03AtanDown)) = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P03AtanSeries.lo = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbc60880e71a5a15
  have hBridge52 : q11EdgeS000G030082P03AtanSeries.hi = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c66a5fce63e39e2
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanH0) - ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) / (13 : Rat))) = q11EdgeS000G030082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanH0) + ((q11EdgeS000G030082P03AtanDown * q11EdgeS000G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P03AtanUp - q11EdgeS000G030082P03AtanDown)) = q11EdgeS000G030082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0e28a8aacd06ae5b : q11EdgeS000G030082P03AtanShifted.lo = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e798aeb18b411f : q11EdgeS000G030082P03AtanShifted.hi = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanShifted_exact : atanS q11EdgeS000G030082P03AtanReduced = q11EdgeS000G030082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P03AtanReduced q11EdgeS000G030082P03AtanRatio q11EdgeS000G030082P03AtanIndex q11EdgeS000G030082P03AtanSeries q11EdgeS000G030082P03AtanShifted
    q11EdgeS000G030082P03AtanIndex_exact q11EdgeS000G030082P03AtanRatio_exact q11EdgeS000G030082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03AtanSeries.lo = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbc60880e71a5a15
  have hBridge5 : q11EdgeS000G030082P03AtanSeries.hi = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c66a5fce63e39e2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P03AtanSeries.lo) = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P03AtanSeries.hi) = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P03AtanShifted.lo = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e28a8aacd06ae5b
  have hBridge17 : q11EdgeS000G030082P03AtanShifted.hi = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2e798aeb18b411f
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P03AtanSeries.lo) = q11EdgeS000G030082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P03AtanSeries.hi) = q11EdgeS000G030082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7a70f3350b3d6cc5 : q11EdgeS000G030082P03AtanPositive.lo = N3.frac (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0872f4813a01b193 : q11EdgeS000G030082P03AtanPositive.hi = N3.frac (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P03AtanPositive_exact : atanP q11EdgeS000G030082P03AtanMagnitude = q11EdgeS000G030082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P03AtanMagnitude q11EdgeS000G030082P03AtanReduced q11EdgeS000G030082P03AtanShifted q11EdgeS000G030082P03AtanPositive
    q11EdgeS000G030082P03AtanReduced_exact q11EdgeS000G030082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03AtanMagnitude = N3.frac (3561951246176883231) (107160435500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (107160435500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107160435499999999 rfl
  have hInt7 : (1 : Int) * 107160435500000000 < (3561951246176883231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3454790810676883230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P03AtanShifted.lo = N3.frac (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e28a8aacd06ae5b
  have hBridge24 : q11EdgeS000G030082P03AtanShifted.hi = N3.frac (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2e798aeb18b411f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (930014794094492138057720243348656581442789669088602278094320074668430491519387288141584571859548721286180951027430791165179225312568306180919966393616925254269 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P03AtanShifted.hi) = N3.frac (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (930014794066368305289243267767487780946542808130754366370847217959949816468422180537260582625065431534058630802637468125732155441648750764927328155489334402435 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P03AtanShifted.lo) = N3.frac (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P03AtanPositive.lo = N3.frac (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a70f3350b3d6cc5
  have hBridge46 : q11EdgeS000G030082P03AtanPositive.hi = N3.frac (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0872f4813a01b193
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P03AtanShifted.hi) = q11EdgeS000G030082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P03AtanShifted.lo) = q11EdgeS000G030082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P03AtanValue_exact : atanI q11EdgeS000G030082P03AtanArgument = q11EdgeS000G030082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P03AtanArgument q11EdgeS000G030082P03AtanMagnitude q11EdgeS000G030082P03AtanPositive q11EdgeS000G030082P03AtanValue
    q11EdgeS000G030082P03AtanMagnitude_exact q11EdgeS000G030082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03AtanArgument = N3.frac (3561951246176883231) (107160435500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (107160435500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107160435499999999 rfl
  have hInt7 : (0 : Int) * 107160435500000000 ≤ (3561951246176883231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3561951246176883231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P03AtanPositive.lo = N3.frac (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a70f3350b3d6cc5
  have hBridge10 : q11EdgeS000G030082P03AtanPositive.hi = N3.frac (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0872f4813a01b193
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694040261010 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 524131511460428181334222500193425916068515037010065936834212756351806679297004083063016939405408793651482433218149605780780557483730732414903014526936561600112748749737951232 rfl
  have hInt13 : (4543581473391522972071547590304996445017212316085278069175067749717493240224205794527994023186794799581413872524988062046377353129123666493060924837005554398167484892474124307 : Int) * 1099511627776 < ((1694040261010 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2424866087193206029360660097678558160163457782270131132011284437166000257883967223431321086770998261525751380512369262191423268938457418186840655978332276799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P03AtanPositive.lo) = N3.frac (1694040261010) 1099511627776 := root129_rdn_cert (1694040261010 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694040261012 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 524131535922931035355168002332753253707379632687936823096685574099961390711213815830207606222838160121518062254210805064467002715525552689026272886247646905878453218101428223 rfl
  have hInt17 : (4543581473394205069785312675609395979033051580163910289487131321004262942290060049332970523276684039673314952630921340440496923483989139576665138381169373612235201352910624749 : Int) * 1099511627776 ≤ (1694040261012 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2424866062730703175339714595539230822524593186592260245748811619417845546469757490664130419953568895055715751476308062907736823706662597912717397619021191494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G030082P03AtanPositive.hi) = N3.frac (1694040261012) 1099511627776 := root129_rup_cert (1694040261012 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P03AtanValue.lo = N3.frac (847020130505) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G030082P03AtanValue.hi = N3.frac (423510065253) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694040261010 : Int) * 549755813888 = (847020130505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P03AtanPositive.lo) = q11EdgeS000G030082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694040261012 : Int) * 274877906944 = (423510065253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P03AtanPositive.hi) = q11EdgeS000G030082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P03 : EV := ⟨⟨((-184254890061 : Rat) / 274877906944), ((-737019560239 : Rat) / 1099511627776)⟩, ⟨((1268982360089 : Rat) / 2199023255552), ((634491180047 : Rat) / 1099511627776)⟩, ⟨((847020130505 : Rat) / 549755813888), ((423510065253 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G030082P03AtU_exact : edge q11EdgeS000G030082P03U q11EdgeS000G030082Y = q11EdgeS000G030082P03 := by
  refine q11Edge082_exact q11EdgeS000G030082P03U q11EdgeS000G030082Y q11EdgeS000G030082P03LogArgument q11EdgeS000G030082P03AtanArgument q11EdgeS000G030082P03LogValue q11EdgeS000G030082P03AtanValue q11EdgeS000G030082P03
    q11EdgeS000G030082P03LogArgument_exact q11EdgeS000G030082P03AtanArgument_exact q11EdgeS000G030082P03LogValue_exact q11EdgeS000G030082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P03U = N3.frac (3561951246176883231) (2001094883672751250) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (2001094883672751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001094883672751249 rfl
  have hInt18 : (0 : Int) * 2001094883672751250 ≤ (3561951246176883231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3561951246176883231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P03LogValue.lo = N3.frac (1268982360089) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082P03LogValue.hi = N3.frac (634491180047) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268982360089 : Int) * (2199023255552 : Int) = (1268982360089 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) = N3.frac (1268982360089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634491180047 : Int) * (1099511627776 : Int) = (634491180047 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) = N3.frac (634491180047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P03AtanValue.lo = N3.frac (847020130505) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G030082P03AtanValue.hi = N3.frac (423510065253) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268982360089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930040895463 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930040895463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3561951246176883231 : Int) * (-930040895463 : Int) * (4400454185762504184367677440000 : Int) = (-3312760326589897235449628680953 : Int) * 2001094883672751250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) - (1 : Rat))) = N3.frac (-3312760326589897235449628680953) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (847020130505 : Int) * (6875709665253912788074496 : Int) = (567294037888641468296875 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.lo) = N3.frac (567294037888641468296875) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3312760326589897235449628680953 : Int) * 6875709665253912788074496 + (567294037888641468296875 : Int) * 4400454185762504184367677440000) * (4400454185762504184367677440000 : Int) = (-2949692142341166695739628680953 : Int) * 4400454185762504184367677440000 * 6875709665253912788074496 := rfl
  have hBridge57 : ((q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.lo)) = N3.frac (-2949692142341166695739628680953) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634491180047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465020447729 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) - (1 : Rat)) = N3.frac (-465020447729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2001094883672751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3561951246176883231 : Int) * (-465020447729 : Int) * (2200227092881252092183838720000 : Int) = (-1656380163286043739609372132399 : Int) * 2001094883672751250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1656380163286043739609372132399) (2200227092881252092183838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3437854832626956394037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (423510065253 : Int) * (3437854832626956394037248 : Int) = (283647018944655610509375 : Int) * 1600875906938201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.hi) = N3.frac (283647018944655610509375) (3437854832626956394037248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3437854832626956394037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1656380163286043739609372132399 : Int) * 3437854832626956394037248 + (283647018944655610509375 : Int) * 2200227092881252092183838720000) * (2200227092881252092183838720000 : Int) = (-1474846071161464148883372132399 : Int) * 2200227092881252092183838720000 * 3437854832626956394037248 := rfl
  have hBridge77 : ((q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.hi)) = N3.frac (-1474846071161464148883372132399) (2200227092881252092183838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4400454185762504184367677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-737019560244 : Int) * 4400454185762504184367677440000 ≤ (-2949692142341166695739628680953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 937034619237070771990898409472 rfl
  have hInt80 : (-2949692142341166695739628680953 : Int) * 1099511627776 < ((-737019560244 : Int)+1) * 4400454185762504184367677440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3463419566525433412376779030527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.lo))) = N3.frac (-737019560244) 1099511627776 := root129_rdn_cert (-737019560244 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2200227092881252092183838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-737019560239 : Int)-1) * 2200227092881252092183838720000 < (-1474846071161464148883372132399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1694274259689848575503814885375 rfl
  have hInt84 : (-1474846071161464148883372132399 : Int) * 1099511627776 ≤ (-737019560239 : Int) * 2200227092881252092183838720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505952833191403516680023834624 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.hi))) = N3.frac (-737019560239) 1099511627776 := root129_rup_cert (-737019560239 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P03.g.lo = N3.frac (-184254890061) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-737019560244 : Int) * 274877906944 = (-184254890061 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.lo))) = q11EdgeS000G030082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P03.g.hi = N3.frac (-737019560239) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-737019560239 : Int) * 1099511627776 = (-737019560239 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P03AtanValue.hi))) = q11EdgeS000G030082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P03.l.lo = N3.frac (1268982360089) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268982360089 : Int) * 2199023255552 = (1268982360089 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.lo) = q11EdgeS000G030082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P03.l.hi = N3.frac (634491180047) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634491180047 : Int) * 1099511627776 = (634491180047 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P03LogValue.hi) = q11EdgeS000G030082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P03.a.lo = N3.frac (847020130505) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847020130505 : Int) * 549755813888 = (847020130505 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G030082P03AtanValue.lo = q11EdgeS000G030082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P03.a.hi = N3.frac (423510065253) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423510065253 : Int) * 274877906944 = (423510065253 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G030082P03AtanValue.hi = q11EdgeS000G030082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P03_exact : edge (q11EdgeS000G030082X - pinnedEdge 3) q11EdgeS000G030082Y = q11EdgeS000G030082P03 := by
  rw [q11EdgeS000G030082P03U_exact]
  exact q11EdgeS000G030082P03AtU_exact

end Li2Lean.P0.Q11Data
end
