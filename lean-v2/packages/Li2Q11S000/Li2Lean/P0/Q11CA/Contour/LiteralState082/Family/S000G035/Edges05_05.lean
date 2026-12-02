/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082P05U : Rat := ((38265989223450210877 : Rat) / 25018543480832802500)
def q11EdgeS000G035082P05LogArgument : Rat := ((1466717027945090162620171446975769109129 : Rat) / 625927517902321521513698960004006250000)
def q11EdgeS000G035082P05AtanArgument : Rat := ((38265989223450210877 : Rat) / 1559197452500000000)
theorem q11EdgeS000G035082P05U_exact : q11EdgeS000G035082X - pinnedEdge 5 = q11EdgeS000G035082P05U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (28 : Int) * 50037086961665605000) * (25018543480832802500 : Int) = (38265989223450210877 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 5) = N3.frac (38265989223450210877) (25018543480832802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P05U = N3.frac (38265989223450210877) (25018543480832802500) := rfl
  have hInt9 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38265989223450210877 : Int) * 25018543480832802500 = (38265989223450210877 : Int) * 25018543480832802500 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 5) = q11EdgeS000G035082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P05LogArgument_exact : q11EdgeS000G035082P05U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P05LogArgument := by
  have hBridge1 : q11EdgeS000G035082P05U = N3.frac (38265989223450210877) (25018543480832802500) := rfl
  have hInt2 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38265989223450210877 : Int) * (38265989223450210877 : Int) * (625927517902321521513698960004006250000 : Int) = (1464285931249207672863921446975769109129 : Int) * 25018543480832802500 * 25018543480832802500 := rfl
  have hBridge6 : (q11EdgeS000G035082P05U * q11EdgeS000G035082P05U) = N3.frac (1464285931249207672863921446975769109129) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05U ^ 2) = (q11EdgeS000G035082P05U * q11EdgeS000G035082P05U) := pow_two q11EdgeS000G035082P05U
  have hBridge8 : (q11EdgeS000G035082P05U ^ 2) = N3.frac (1464285931249207672863921446975769109129) (625927517902321521513698960004006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1464285931249207672863921446975769109129 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 625927517902321521513698960004006250000) * (625927517902321521513698960004006250000 : Int) = (1466717027945090162620171446975769109129 : Int) * 625927517902321521513698960004006250000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P05U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (1466717027945090162620171446975769109129) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P05LogArgument = N3.frac (1466717027945090162620171446975769109129) (625927517902321521513698960004006250000) := rfl
  have hInt23 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1466717027945090162620171446975769109129 : Int) * 625927517902321521513698960004006250000 = (1466717027945090162620171446975769109129 : Int) * 625927517902321521513698960004006250000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P05U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P05AtanArgument_exact : q11EdgeS000G035082P05U / q11EdgeS000G035082Y = q11EdgeS000G035082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P05U = N3.frac (38265989223450210877) (25018543480832802500) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38265989223450210877 : Int) * 10007417392333121 * (1559197452500000000 : Int) = (38265989223450210877 : Int) * 25018543480832802500 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P05U / q11EdgeS000G035082Y) = N3.frac (38265989223450210877) (1559197452500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P05AtanArgument = N3.frac (38265989223450210877) (1559197452500000000) := rfl
  have hInt10 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38265989223450210877 : Int) * 1559197452500000000 = (38265989223450210877 : Int) * 1559197452500000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P05U / q11EdgeS000G035082Y) = q11EdgeS000G035082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P05LogK : Int := 1
def q11EdgeS000G035082P05LogDown : Rat := ((1288226176959 : Rat) / 1099511627776)
def q11EdgeS000G035082P05LogUp : Rat := ((20128534015 : Rat) / 17179869184)
def q11EdgeS000G035082P05LogY : Rat := ((188714549183 : Rat) / 2387737804735)
theorem q11EdgeS000G035082P05LogK_exact : logRed q11EdgeS000G035082P05LogArgument = q11EdgeS000G035082P05LogK := by
  have hBridge1 : q11EdgeS000G035082P05LogArgument = N3.frac (1466717027945090162620171446975769109129) (625927517902321521513698960004006250000) := rfl
  have hInt2 : (625927517902321521513698960004006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (209320837499898610599117751893627126969 : Int) * 1466717027945090162620171446975769109129 + (-490495189752528648423817745217991934864 : Int) * 625927517902321521513698960004006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P05LogArgument.num = (1466717027945090162620171446975769109129 : Int) ∧ q11EdgeS000G035082P05LogArgument.den = (625927517902321521513698960004006250000 : Nat) := N3.canonical hInt2 (209320837499898610599117751893627126969) (-490495189752528648423817745217991934864) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1466717027945090162620171446975769109129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1466717027945090162620171446975769109129 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1466717027945090162620171446975769109129 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 625927517902321521513698960004006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (625927517902321521513698960004006250000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 625927517902321521513698960004006250000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1466717027945090162620171446975769109129 : Int) * 1 * (2503710071609286086054795840016025000000 : Int) = (1466717027945090162620171446975769109129 : Int) * 625927517902321521513698960004006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P05LogArgument / pow2z (2 : Int)) = N3.frac (1466717027945090162620171446975769109129) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1466717027945090162620171446975769109129 : Int) * 3 ≤ (4 : Int) * 2503710071609286086054795840016025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5614689202601873856358669019136792672613 rfl
  have hBridge42 : (q11EdgeS000G035082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1466717027945090162620171446975769109129 : Int) * 3 < (2 : Int) * 2503710071609286086054795840016025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607269059383301684249077339104742672612 rfl
  have hBridge46 : (q11EdgeS000G035082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1466717027945090162620171446975769109129 : Int) - (Nat.log2 625927517902321521513698960004006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G035082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS000G035082P05LogDown_exact : rdn (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK) = q11EdgeS000G035082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogArgument = N3.frac (1466717027945090162620171446975769109129) (625927517902321521513698960004006250000) := rfl
  have hInt10 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251855035804643043027397920008012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1466717027945090162620171446975769109129 : Int) * 1 * (1251855035804643043027397920008012500000 : Int) = (1466717027945090162620171446975769109129 : Int) * 625927517902321521513698960004006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK) = N3.frac (1466717027945090162620171446975769109129) (1251855035804643043027397920008012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1251855035804643043027397920008012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288226176959 : Int) * 1251855035804643043027397920008012500000 ≤ (1466717027945090162620171446975769109129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195595348748292890974728085080184067104 rfl
  have hInt18 : (1466717027945090162620171446975769109129 : Int) * 1099511627776 < ((1288226176959 : Int)+1) * 1251855035804643043027397920008012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56259687056350152052669834927828432895 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK)) = N3.frac (1288226176959) 1099511627776 := root129_rdn_cert (1288226176959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P05LogDown = N3.frac (1288226176959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288226176959 : Int) * 1099511627776 = (1288226176959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK)) = q11EdgeS000G035082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P05LogUp_exact : rup (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK) = q11EdgeS000G035082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogArgument = N3.frac (1466717027945090162620171446975769109129) (625927517902321521513698960004006250000) := rfl
  have hInt10 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251855035804643043027397920008012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1466717027945090162620171446975769109129 : Int) * 1 * (1251855035804643043027397920008012500000 : Int) = (1466717027945090162620171446975769109129 : Int) * 625927517902321521513698960004006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK) = N3.frac (1466717027945090162620171446975769109129) (1251855035804643043027397920008012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1251855035804643043027397920008012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288226176960 : Int)-1) * 1251855035804643043027397920008012500000 < (1466717027945090162620171446975769109129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195595348748292890974728085080184067103 rfl
  have hInt18 : (1466717027945090162620171446975769109129 : Int) * 1099511627776 ≤ (1288226176960 : Int) * 1251855035804643043027397920008012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56259687056350152052669834927828432896 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK)) = N3.frac (1288226176960) 1099511627776 := root129_rup_cert (1288226176960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P05LogUp = N3.frac (20128534015) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288226176960 : Int) * 17179869184 = (20128534015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P05LogArgument / pow2z q11EdgeS000G035082P05LogK)) = q11EdgeS000G035082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P05LogY_exact : logCoordinate q11EdgeS000G035082P05LogDown = q11EdgeS000G035082P05LogY := by
  have hBridge1 : q11EdgeS000G035082P05LogDown = N3.frac (1288226176959) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288226176959 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188714549183 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P05LogDown - (1 : Rat)) = N3.frac (188714549183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288226176959 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387737804735 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P05LogDown + (1 : Rat)) = N3.frac (2387737804735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188714549183 : Int) * 1099511627776 * (2387737804735 : Int) = (188714549183 : Int) * 1099511627776 * (2387737804735 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P05LogDown - (1 : Rat)) / (q11EdgeS000G035082P05LogDown + (1 : Rat))) = N3.frac (188714549183) (2387737804735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P05LogDown = ((q11EdgeS000G035082P05LogDown - (1 : Rat)) / (q11EdgeS000G035082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P05LogDown = N3.frac (188714549183) (2387737804735) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt23 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188714549183 : Int) * 2387737804735 = (188714549183 : Int) * 2387737804735 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P05LogDown = q11EdgeS000G035082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P05LogH0 : Rat := ((4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612 : Rat) / 4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125)
def q11EdgeS000G035082P05LogH1 : Rat := ((244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183 : Rat) / 732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125)
def q11EdgeS000G035082P05LogH2 : Rat := ((25800367159178248193351266524270608995207380185884929486654140481064375957472 : Rat) / 128426027249344059309963091358832999390228776146783042456652052310605131203125)
def q11EdgeS000G035082P05LogH3 : Rat := ((3233682188408517004190515127622881330868401013821423 : Rat) / 22525776825719592264938470371278433048561644012083125)
def q11EdgeS000G035082P05LogH4 : Rat := ((63034728695427973206329876 : Rat) / 564427890591910981853602275)
def q11EdgeS000G035082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P05LogP1 : Rat := ((35613181073342925967489 : Rat) / 5701291824160716988420225)
def q11EdgeS000G035082P05LogP2 : Rat := ((1268298666162710800478756534490572266684965121 : Rat) / 32504728464241835880142092887847666736741189050625)
def q11EdgeS000G035082P05LogP3 : Rat := ((45168150053131930365141587381043807173825568593164568219889144951169 : Rat) / 185318942639746117330394071224867242987343111322919253184202095686298890625)
def q11EdgeS000G035082P05LogP4 : Rat := ((1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641 : Rat) / 1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625)
def q11EdgeS000G035082P05LogP5 : Rat := ((57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449 : Rat) / 6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625)
def q11EdgeS000G035082P05LogP6 : Rat := ((2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561 : Rat) / 34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625)
theorem q11EdgeS000G035082P05LogH6_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 6 0 = q11EdgeS000G035082P05LogH6 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P05LogH5_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 5 1 = q11EdgeS000G035082P05LogH5 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35613181073342925967489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5701291824160716988420225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH6)) = q11EdgeS000G035082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 5 0 q11EdgeS000G035082P05LogH6 q11EdgeS000G035082P05LogH5 q11EdgeS000G035082P05LogH6_exact hBridge32
theorem q11EdgeS000G035082P05LogH4_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 4 2 = q11EdgeS000G035082P05LogH4 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH4 = N3.frac (63034728695427973206329876) (564427890591910981853602275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62714210065767886872622475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35613181073342925967489 : Int) * (1 : Int) * (62714210065767886872622475 : Int) = (35613181073342925967489 : Int) * 5701291824160716988420225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH5) = N3.frac (35613181073342925967489) (62714210065767886872622475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62714210065767886872622475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564427890591910981853602275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62714210065767886872622475 + (35613181073342925967489 : Int) * 9) * (564427890591910981853602275 : Int) = (63034728695427973206329876 : Int) * 9 * 62714210065767886872622475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH5)) = N3.frac (63034728695427973206329876) (564427890591910981853602275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564427890591910981853602275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564427890591910981853602275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63034728695427973206329876 : Int) * 564427890591910981853602275 = (63034728695427973206329876 : Int) * 564427890591910981853602275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH5)) = q11EdgeS000G035082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 4 1 q11EdgeS000G035082P05LogH5 q11EdgeS000G035082P05LogH4 q11EdgeS000G035082P05LogH5_exact hBridge32
theorem q11EdgeS000G035082P05LogH3_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 3 3 = q11EdgeS000G035082P05LogH3 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH3 = N3.frac (3233682188408517004190515127622881330868401013821423) (22525776825719592264938470371278433048561644012083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P05LogH4 = N3.frac (63034728695427973206329876) (564427890591910981853602275) := rfl
  have hInt19 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564427890591910981853602275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3217968117959941752134067195896919006937377716011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35613181073342925967489 : Int) * (63034728695427973206329876 : Int) * (3217968117959941752134067195896919006937377716011875 : Int) = (2244867206939321722349704532280331990146185401364 : Int) * 5701291824160716988420225 * 564427890591910981853602275 := rfl
  have hBridge23 : ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH4) = N3.frac (2244867206939321722349704532280331990146185401364) (3217968117959941752134067195896919006937377716011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3217968117959941752134067195896919006937377716011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22525776825719592264938470371278433048561644012083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3217968117959941752134067195896919006937377716011875 + (2244867206939321722349704532280331990146185401364 : Int) * 7) * (22525776825719592264938470371278433048561644012083125 : Int) = (3233682188408517004190515127622881330868401013821423 : Int) * 7 * 3217968117959941752134067195896919006937377716011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH4)) = N3.frac (3233682188408517004190515127622881330868401013821423) (22525776825719592264938470371278433048561644012083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22525776825719592264938470371278433048561644012083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22525776825719592264938470371278433048561644012083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3233682188408517004190515127622881330868401013821423 : Int) * 22525776825719592264938470371278433048561644012083125 = (3233682188408517004190515127622881330868401013821423 : Int) * 22525776825719592264938470371278433048561644012083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH4)) = q11EdgeS000G035082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 3 2 q11EdgeS000G035082P05LogH4 q11EdgeS000G035082P05LogH3 q11EdgeS000G035082P05LogH4_exact hBridge32
theorem q11EdgeS000G035082P05LogH2_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 2 4 = q11EdgeS000G035082P05LogH2 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH2 = N3.frac (25800367159178248193351266524270608995207380185884929486654140481064375957472) (128426027249344059309963091358832999390228776146783042456652052310605131203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P05LogH3 = N3.frac (3233682188408517004190515127622881330868401013821423) (22525776825719592264938470371278433048561644012083125) := rfl
  have hInt19 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22525776825719592264938470371278433048561644012083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35613181073342925967489 : Int) * (3233682188408517004190515127622881330868401013821423 : Int) * (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) = (115161709309436331358648252504009117161624956528320995323730018943349716847 : Int) * 5701291824160716988420225 * 22525776825719592264938470371278433048561644012083125 := rfl
  have hBridge23 : ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH3) = N3.frac (115161709309436331358648252504009117161624956528320995323730018943349716847) (128426027249344059309963091358832999390228776146783042456652052310605131203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128426027249344059309963091358832999390228776146783042456652052310605131203125 + (115161709309436331358648252504009117161624956528320995323730018943349716847 : Int) * 5) * (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) = (25800367159178248193351266524270608995207380185884929486654140481064375957472 : Int) * 5 * 128426027249344059309963091358832999390228776146783042456652052310605131203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH3)) = N3.frac (25800367159178248193351266524270608995207380185884929486654140481064375957472) (128426027249344059309963091358832999390228776146783042456652052310605131203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25800367159178248193351266524270608995207380185884929486654140481064375957472 : Int) * 128426027249344059309963091358832999390228776146783042456652052310605131203125 = (25800367159178248193351266524270608995207380185884929486654140481064375957472 : Int) * 128426027249344059309963091358832999390228776146783042456652052310605131203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH3)) = q11EdgeS000G035082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 2 3 q11EdgeS000G035082P05LogH3 q11EdgeS000G035082P05LogH2 q11EdgeS000G035082P05LogH3_exact hBridge32
theorem q11EdgeS000G035082P05LogH1_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 1 5 = q11EdgeS000G035082P05LogH1 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH1 = N3.frac (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183) (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P05LogH2 = N3.frac (25800367159178248193351266524270608995207380185884929486654140481064375957472) (128426027249344059309963091358832999390228776146783042456652052310605131203125) := rfl
  have hInt19 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128426027249344059309963091358832999390228776146783042456652052310605131203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35613181073342925967489 : Int) * (25800367159178248193351266524270608995207380185884929486654140481064375957472 : Int) * (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) = (918833147398545182662386392650641696808362016635601109564488479983160363981194804337164116318627808 : Int) * 5701291824160716988420225 * 128426027249344059309963091358832999390228776146783042456652052310605131203125 := rfl
  have hBridge23 : ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH2) = N3.frac (918833147398545182662386392650641696808362016635601109564488479983160363981194804337164116318627808) (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 + (918833147398545182662386392650641696808362016635601109564488479983160363981194804337164116318627808 : Int) * 3) * (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) = (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183 : Int) * 3 * 732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH2)) = N3.frac (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183) (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183 : Int) * 732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 = (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183 : Int) * 732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH2)) = q11EdgeS000G035082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 1 4 q11EdgeS000G035082P05LogH2 q11EdgeS000G035082P05LogH1 q11EdgeS000G035082P05LogH2_exact hBridge32
theorem q11EdgeS000G035082P05LogH0_exact : hsum (q11EdgeS000G035082P05LogY ^ 2) 0 6 = q11EdgeS000G035082P05LogH0 := by
  have hBridge1 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt2 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge6 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge8 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P05LogH0 = N3.frac (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612) (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P05LogH1 = N3.frac (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183) (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125) := rfl
  have hInt19 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35613181073342925967489 : Int) * (244983586202774124863046381057559262817741033302785396630214929873537988846830978663182199932096362183 : Int) * (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) = (8724644815436310636984293243504610732004651289032947033570780571712262443143341408602401969361964522682966137464582627068487 : Int) * 5701291824160716988420225 * 732194259166126739041151983994725863362798013858449386561951324180664485448549351576535107447333203125 := rfl
  have hBridge23 : ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH1) = N3.frac (8724644815436310636984293243504610732004651289032947033570780571712262443143341408602401969361964522682966137464582627068487) (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 + (8724644815436310636984293243504610732004651289032947033570780571712262443143341408602401969361964522682966137464582627068487 : Int) * 1) * (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) = (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612 : Int) * 1 * 4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH1)) = N3.frac (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612) (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612 : Int) * 4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 = (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612 : Int) * 4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P05LogY ^ 2) * q11EdgeS000G035082P05LogH1)) = q11EdgeS000G035082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 0 5 q11EdgeS000G035082P05LogH1 q11EdgeS000G035082P05LogH0 q11EdgeS000G035082P05LogH1_exact hBridge32
theorem q11EdgeS000G035082P05LogP0_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P05LogP0 := by
  have hBridge1 : q11EdgeS000G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P05LogP1_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P05LogP1 := by
  have hBridge1 : q11EdgeS000G035082P05LogP1 = N3.frac (35613181073342925967489) (5701291824160716988420225) := rfl
  have hBridge2 : q11EdgeS000G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt4 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge8 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge10 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35613181073342925967489 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 1 * 5701291824160716988420225 := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogP0 * (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35613181073342925967489 : Int) * 5701291824160716988420225 = (35613181073342925967489 : Int) * 5701291824160716988420225 := rfl
  have hBridge19 : (q11EdgeS000G035082P05LogP0 * (q11EdgeS000G035082P05LogY ^ 2)) = q11EdgeS000G035082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 0 q11EdgeS000G035082P05LogP0 q11EdgeS000G035082P05LogP1 q11EdgeS000G035082P05LogP0_exact hBridge19
theorem q11EdgeS000G035082P05LogP2_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P05LogP2 := by
  have hBridge1 : q11EdgeS000G035082P05LogP2 = N3.frac (1268298666162710800478756534490572266684965121) (32504728464241835880142092887847666736741189050625) := rfl
  have hBridge2 : q11EdgeS000G035082P05LogP1 = N3.frac (35613181073342925967489) (5701291824160716988420225) := rfl
  have hBridge3 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt4 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge8 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge10 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge9.trans hBridge8
  have hInt11 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32504728464241835880142092887847666736741189050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35613181073342925967489 : Int) * (35613181073342925967489 : Int) * (32504728464241835880142092887847666736741189050625 : Int) = (1268298666162710800478756534490572266684965121 : Int) * 5701291824160716988420225 * 5701291824160716988420225 := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogP1 * (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (1268298666162710800478756534490572266684965121) (32504728464241835880142092887847666736741189050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32504728464241835880142092887847666736741189050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32504728464241835880142092887847666736741189050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1268298666162710800478756534490572266684965121 : Int) * 32504728464241835880142092887847666736741189050625 = (1268298666162710800478756534490572266684965121 : Int) * 32504728464241835880142092887847666736741189050625 := rfl
  have hBridge19 : (q11EdgeS000G035082P05LogP1 * (q11EdgeS000G035082P05LogY ^ 2)) = q11EdgeS000G035082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 1 q11EdgeS000G035082P05LogP1 q11EdgeS000G035082P05LogP2 q11EdgeS000G035082P05LogP1_exact hBridge19
theorem q11EdgeS000G035082P05LogP3_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P05LogP3 := by
  have hBridge1 : q11EdgeS000G035082P05LogP3 = N3.frac (45168150053131930365141587381043807173825568593164568219889144951169) (185318942639746117330394071224867242987343111322919253184202095686298890625) := rfl
  have hBridge2 : q11EdgeS000G035082P05LogP2 = N3.frac (1268298666162710800478756534490572266684965121) (32504728464241835880142092887847666736741189050625) := rfl
  have hBridge3 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt4 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge8 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge10 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge9.trans hBridge8
  have hInt11 : (32504728464241835880142092887847666736741189050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185318942639746117330394071224867242987343111322919253184202095686298890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268298666162710800478756534490572266684965121 : Int) * (35613181073342925967489 : Int) * (185318942639746117330394071224867242987343111322919253184202095686298890625 : Int) = (45168150053131930365141587381043807173825568593164568219889144951169 : Int) * 32504728464241835880142092887847666736741189050625 * 5701291824160716988420225 := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogP2 * (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (45168150053131930365141587381043807173825568593164568219889144951169) (185318942639746117330394071224867242987343111322919253184202095686298890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185318942639746117330394071224867242987343111322919253184202095686298890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185318942639746117330394071224867242987343111322919253184202095686298890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45168150053131930365141587381043807173825568593164568219889144951169 : Int) * 185318942639746117330394071224867242987343111322919253184202095686298890625 = (45168150053131930365141587381043807173825568593164568219889144951169 : Int) * 185318942639746117330394071224867242987343111322919253184202095686298890625 := rfl
  have hBridge19 : (q11EdgeS000G035082P05LogP2 * (q11EdgeS000G035082P05LogY ^ 2)) = q11EdgeS000G035082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 2 q11EdgeS000G035082P05LogP2 q11EdgeS000G035082P05LogP3 q11EdgeS000G035082P05LogP2_exact hBridge19
theorem q11EdgeS000G035082P05LogP4_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P05LogP4 := by
  have hBridge1 : q11EdgeS000G035082P05LogP4 = N3.frac (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641) (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625) := rfl
  have hBridge2 : q11EdgeS000G035082P05LogP3 = N3.frac (45168150053131930365141587381043807173825568593164568219889144951169) (185318942639746117330394071224867242987343111322919253184202095686298890625) := rfl
  have hBridge3 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt4 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge8 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge10 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge9.trans hBridge8
  have hInt11 : (185318942639746117330394071224867242987343111322919253184202095686298890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45168150053131930365141587381043807173825568593164568219889144951169 : Int) * (35613181073342925967489 : Int) * (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 : Int) = (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641 : Int) * 185318942639746117330394071224867242987343111322919253184202095686298890625 * 5701291824160716988420225 := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogP3 * (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641) (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641 : Int) * 1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 = (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641 : Int) * 1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 := rfl
  have hBridge19 : (q11EdgeS000G035082P05LogP3 * (q11EdgeS000G035082P05LogY ^ 2)) = q11EdgeS000G035082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 3 q11EdgeS000G035082P05LogP3 q11EdgeS000G035082P05LogP4 q11EdgeS000G035082P05LogP3_exact hBridge19
theorem q11EdgeS000G035082P05LogP5_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P05LogP5 := by
  have hBridge1 : q11EdgeS000G035082P05LogP5 = N3.frac (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449) (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625) := rfl
  have hBridge2 : q11EdgeS000G035082P05LogP4 = N3.frac (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641) (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625) := rfl
  have hBridge3 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt4 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge8 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge10 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge9.trans hBridge8
  have hInt11 : (1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1608581506590111338408472952658789308519860041699327730009909891322125767549045588986544641 : Int) * (35613181073342925967489 : Int) * (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 : Int) = (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449 : Int) * 1056557372534093418529800842705232126064643598641341106150001910794609647111903826228766388812890625 * 5701291824160716988420225 := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogP4 * (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449) (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449 : Int) * 6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 = (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449 : Int) * 6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 := rfl
  have hBridge19 : (q11EdgeS000G035082P05LogP4 * (q11EdgeS000G035082P05LogY ^ 2)) = q11EdgeS000G035082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 4 q11EdgeS000G035082P05LogP4 q11EdgeS000G035082P05LogP5 q11EdgeS000G035082P05LogP4_exact hBridge19
theorem q11EdgeS000G035082P05LogP6_exact : (q11EdgeS000G035082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P05LogP6 := by
  have hBridge1 : q11EdgeS000G035082P05LogP6 = N3.frac (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561) (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625) := rfl
  have hBridge2 : q11EdgeS000G035082P05LogP5 = N3.frac (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449) (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625) := rfl
  have hBridge3 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hInt4 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge8 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge10 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge9.trans hBridge8
  have hInt11 : (6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57286704465424402255403654060544374702039841100179071386583590889523150860042618793098642039392558457018013176449 : Int) * (35613181073342925967489 : Int) * (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 : Int) = (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561 : Int) * 6023741909785355687323028888273522348835622082675567539530754102697759473979661399635615486999700904461378032562334462890625 * 5701291824160716988420225 := rfl
  have hBridge15 : (q11EdgeS000G035082P05LogP5 * (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561) (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561 : Int) * 34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 = (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561 : Int) * 34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 := rfl
  have hBridge19 : (q11EdgeS000G035082P05LogP5 * (q11EdgeS000G035082P05LogY ^ 2)) = q11EdgeS000G035082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05LogY ^ 2) 5 q11EdgeS000G035082P05LogP5 q11EdgeS000G035082P05LogP6 q11EdgeS000G035082P05LogP5_exact hBridge19
def q11EdgeS000G035082P05LogPositive : QI := ⟨((234071536625 : Rat) / 274877906944), ((468143073251 : Rat) / 549755813888)⟩
theorem q11EdgeS000G035082P05LogPositive_exact : logPos q11EdgeS000G035082P05LogArgument q11EdgeS000G035082P05LogK = q11EdgeS000G035082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P05LogArgument q11EdgeS000G035082P05LogK q11EdgeS000G035082P05LogDown q11EdgeS000G035082P05LogUp q11EdgeS000G035082P05LogY q11EdgeS000G035082P05LogH0 q11EdgeS000G035082P05LogP6 q11EdgeS000G035082P05LogPositive
    q11EdgeS000G035082P05LogDown_exact q11EdgeS000G035082P05LogUp_exact q11EdgeS000G035082P05LogY_exact q11EdgeS000G035082P05LogH0_exact q11EdgeS000G035082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05LogDown = N3.frac (1288226176959) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P05LogUp = N3.frac (20128534015) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G035082P05LogY = N3.frac (188714549183) (2387737804735) := rfl
  have hBridge7 : q11EdgeS000G035082P05LogH0 = N3.frac (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612) (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125) := rfl
  have hBridge8 : q11EdgeS000G035082P05LogP6 = N3.frac (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561) (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288226176959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288226176958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387737804735 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387737804734 rfl
  have hInt15 : (0 : Int) * 2387737804735 ≤ (188714549183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188714549183 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G035082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188714549183 : Int) * (4183177788296687801951843312817055598475090754583201251928383373741259577911048691356083934460154691314417942703162365410271612 : Int) * (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) = (789426510470748451997437298254123893019673014006180115322626077777574401332064418664025488615957011047842907765273610176851320096162692996 : Int) * 2387737804735 * 4174453143481251491314859019573550987743086103294168304894812593169547315467905349947481532490792726791734976565697782783203125 := rfl
  have hBridge21 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0) = N3.frac (789426510470748451997437298254123893019673014006180115322626077777574401332064418664025488615957011047842907765273610176851320096162692996) (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (789426510470748451997437298254123893019673014006180115322626077777574401332064418664025488615957011047842907765273610176851320096162692996 : Int) * (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) = (1578853020941496903994874596508247786039346028012360230645252155555148802664128837328050977231914022095685815530547220353702640192325385992 : Int) * 1 * 9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) = N3.frac (1578853020941496903994874596508247786039346028012360230645252155555148802664128837328050977231914022095685815530547220353702640192325385992) (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82002343275700302041603547880229155990195350030460628724810760137907653632594783692104037252942241452741571972578688801085586256518731799304524384298128662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188714549183 : Int) * (2040161779222242003867542004456442332962243326637538350626497339425534884844354956198278479180693748596090772034318027340211323394466561 : Int) * (82002343275700302041603547880229155990195350030460628724810760137907653632594783692104037252942241452741571972578688801085586256518731799304524384298128662109375 : Int) = (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * 2387737804735 * 34343110501113511633828082084244420522763436946542352674959838648101486534172321999843572683601576687309681305111200995931818619607886023105712890625 := rfl
  have hBridge31 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) = N3.frac (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663) (82002343275700302041603547880229155990195350030460628724810760137907653632594783692104037252942241452741571972578688801085586256518731799304524384298128662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387737804735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188714549183 : Int) * (188714549183 : Int) * (5701291824160716988420225 : Int) = (35613181073342925967489 : Int) * 2387737804735 * 2387737804735 := rfl
  have hBridge36 : (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) = N3.frac (35613181073342925967489) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G035082P05LogY ^ 2) = (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogY) := pow_two q11EdgeS000G035082P05LogY
  have hBridge38 : (q11EdgeS000G035082P05LogY ^ 2) = N3.frac (35613181073342925967489) (5701291824160716988420225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5701291824160716988420225 - (35613181073342925967489 : Int) * 1) * (5701291824160716988420225 : Int) = (5665678643087374062452736 : Int) * 1 * 5701291824160716988420225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2)) = N3.frac (5665678643087374062452736) (5701291824160716988420225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82002343275700302041603547880229155990195350030460628724810760137907653632594783692104037252942241452741571972578688801085586256518731799304524384298128662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5701291824160716988420225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81490114751080648100428128144217215277693320222105943087518381536512364778086605735733845284115043377464690793297061950071950601835464487656006195609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5665678643087374062452736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * 5701291824160716988420225 * (81490114751080648100428128144217215277693320222105943087518381536512364778086605735733845284115043377464690793297061950071950601835464487656006195609600000000000 : Int) = (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * 82002343275700302041603547880229155990195350030460628724810760137907653632594783692104037252942241452741571972578688801085586256518731799304524384298128662109375 * (5665678643087374062452736 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))) = N3.frac (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663) (81490114751080648100428128144217215277693320222105943087518381536512364778086605735733845284115043377464690793297061950071950601835464487656006195609600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81490114751080648100428128144217215277693320222105943087518381536512364778086605735733845284115043377464690793297061950071950601835464487656006195609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * (40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 : Int) = (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * 1 * 81490114751080648100428128144217215277693320222105943087518381536512364778086605735733845284115043377464690793297061950071950601835464487656006195609600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2)))) = N3.frac (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663) (40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G035082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G035082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G035082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G035082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((20128534015 : Int) * 1099511627776 - (1288226176959 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G035082P05LogUp - q11EdgeS000G035082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288226176959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288226176959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288226176959 : Int) = (1 : Int) * 1099511627776 * (1288226176959 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G035082P05LogUp - q11EdgeS000G035082P05LogDown) / q11EdgeS000G035082P05LogDown) = N3.frac (1) (1288226176959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9412108253749814855599448800657088364573578485653236426608373067467178131869002962477259130315287510097171786625810655233310294511996148324268715592908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1578853020941496903994874596508247786039346028012360230645252155555148802664128837328050977231914022095685815530547220353702640192325385992 : Int) * 40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 - (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * 9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875) * (9412108253749814855599448800657088364573578485653236426608373067467178131869002962477259130315287510097171786625810655233310294511996148324268715592908800000000000 : Int) = (1490878973553614657081694127303489406925236287118860377281602284991675222690649172324309973745153700068192533843107223643472488033926305785236469382729671851020199 : Int) * 9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 * 40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) = N3.frac (1490878973553614657081694127303489406925236287118860377281602284991675222690649172324309973745153700068192533843107223643472488033926305785236469382729671851020199) (9412108253749814855599448800657088364573578485653236426608373067467178131869002962477259130315287510097171786625810655233310294511996148324268715592908800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G035082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9412108253749814855599448800657088364573578485653236426608373067467178131869002962477259130315287510097171786625810655233310294511996148324268715592908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1490878973553614657081694127303489406925236287118860377281602284991675222690649172324309973745153700068192533843107223643472488033926305785236469382729671851020199 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9412108253749814855599448800657088364573578485653236426608373067467178131869002962477259130315287510097171786625810655233310294511996148324268715592908800000000000) * (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 : Int) = (78270071023098526544675770535726844604871162247788423541704187571866995668937452936702273890508459503239752669189706663390488383622630423366759135253137759483678609639279 : Int) * 9412108253749814855599448800657088364573578485653236426608373067467178131869002962477259130315287510097171786625810655233310294511996148324268715592908800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogK : Rat) * L2.lo)) = N3.frac (78270071023098526544675770535726844604871162247788423541704187571866995668937452936702273890508459503239752669189706663390488383622630423366759135253137759483678609639279) (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1578853020941496903994874596508247786039346028012360230645252155555148802664128837328050977231914022095685815530547220353702640192325385992 : Int) * 40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 + (385008210426312576126389731817313691825006530346753265083352831024038747992042264681389834759275471963497609200602750334357848462338578335883369663 : Int) * 9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875) * (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 : Int) = (298175794710758506174982216742731959796267177208896706059724497000028746339716455645176459454287300434370263822230871907784633300916155822245213961184169993560901 : Int) * 9967499584785043411502586394082565031342267304453702880257155976303887562689048829632361501931519002069601892486895893366222308119091796875 * 40745057375540324050214064072108607638846660111052971543759190768256182389043302867866922642057521688732345396648530975035975300917732243828003097804800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) = N3.frac (298175794710758506174982216742731959796267177208896706059724497000028746339716455645176459454287300434370263822230871907784633300916155822245213961184169993560901) (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288226176959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((298175794710758506174982216742731959796267177208896706059724497000028746339716455645176459454287300434370263822230871907784633300916155822245213961184169993560901 : Int) * 1288226176959 + (1 : Int) * 1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000) * (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 : Int) = (298175794712219757067425364369990630858692749381130374430672549617135707030513550831588341763940397167521677239036981653072174240711428463591334820176809993560901 : Int) * 1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 * 1288226176959 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogUp - q11EdgeS000G035082P05LogDown) / q11EdgeS000G035082P05LogDown)) = N3.frac (298175794712219757067425364369990630858692749381130374430672549617135707030513550831588341763940397167521677239036981653072174240711428463591334820176809993560901) (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G035082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((298175794712219757067425364369990630858692749381130374430672549617135707030513550831588341763940397167521677239036981653072174240711428463591334820176809993560901 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000) * (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 : Int) = (78270071023171613734762145563072680173463221901962726112371512196668329154176973980658317964789878338512146336009950531866909818742324243561617680298707820666379534596241 : Int) * 1882421650749962971119889760131417672914715697130647285321674613493435626373800592495451826063057502019434357325162131046662058902399229664853743118581760000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogUp - q11EdgeS000G035082P05LogDown) / q11EdgeS000G035082P05LogDown)) + ((q11EdgeS000G035082P05LogK : Rat) * L2.hi)) = N3.frac (78270071023171613734762145563072680173463221901962726112371512196668329154176973980658317964789878338512146336009950531866909818742324243561617680298707820666379534596241) (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936286146500 : Int) * 91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 ≤ (78270071023098526544675770535726844604871162247788423541704187571866995668937452936702273890508459503239752669189706663390488383622630423366759135253137759483678609639279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28917899198934596602130006280777602299756152487859009418047591356410619634859391208131789974254179372879124347529647532606151884072041245362019933469049388916137477013504 rfl
  have hInt114 : (78270071023098526544675770535726844604871162247788423541704187571866995668937452936702273890508459503239752669189706663390488383622630423366759135253137759483678609639279 : Int) * 1099511627776 < ((936286146500 : Int)+1) * 91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62997220466590939097083360913139276260532699911098377560549801880573541809173840847310193720231050217913568881238034647406643960771671140617166742242950611083862522986495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogK : Rat) * L2.lo))) = N3.frac (936286146500) 1099511627776 := root129_rdn_cert (936286146500 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936286146502 : Int)-1) * 91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 < (78270071023171613734762145563072680173463221901962726112371512196668329154176973980658317964789878338512146336009950531866909818742324243561617680298707820666379534596241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17362994874853197259132818004354734609150352792872991229772839090547510477543025859451687360944514743486168936555350556425881676405109228500591326600455120526248840790015 rfl
  have hInt118 : (78270071023171613734762145563072680173463221901962726112371512196668329154176973980658317964789878338512146336009950531866909818742324243561617680298707820666379534596241 : Int) * 1099511627776 ≤ (936286146502 : Int) * 91915119665525535699213367193916878560288852398957386978597393236984161444033232055441983694485229590792693228767682180012795844843712385979186675712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74552124790672338440080549189562143951138499606084395748824554146436650966490206195990296333540714847306524292212331623586914168438603157478595349111544879473751159209984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogUp - q11EdgeS000G035082P05LogDown) / q11EdgeS000G035082P05LogDown)) + ((q11EdgeS000G035082P05LogK : Rat) * L2.hi))) = N3.frac (936286146502) 1099511627776 := root129_rup_cert (936286146502 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G035082P05LogPositive.lo = N3.frac (234071536625) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G035082P05LogPositive.hi = N3.frac (468143073251) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936286146500 : Int) * 274877906944 = (234071536625 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogK : Rat) * L2.lo))) = q11EdgeS000G035082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936286146502 : Int) * 549755813888 = (468143073251 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P05LogY * q11EdgeS000G035082P05LogP6) / ((1 : Rat) - (q11EdgeS000G035082P05LogY ^ 2))))) + ((q11EdgeS000G035082P05LogUp - q11EdgeS000G035082P05LogDown) / q11EdgeS000G035082P05LogDown)) + ((q11EdgeS000G035082P05LogK : Rat) * L2.hi))) = q11EdgeS000G035082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G035082P05LogValue : QI := ⟨((234071536625 : Rat) / 274877906944), ((468143073251 : Rat) / 549755813888)⟩
theorem q11EdgeS000G035082P05LogValue_exact : logI q11EdgeS000G035082P05LogArgument = q11EdgeS000G035082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P05LogArgument q11EdgeS000G035082P05LogK q11EdgeS000G035082P05LogPositive q11EdgeS000G035082P05LogValue q11EdgeS000G035082P05LogK_exact q11EdgeS000G035082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05LogArgument = N3.frac (1466717027945090162620171446975769109129) (625927517902321521513698960004006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625927517902321521513698960004006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625927517902321521513698960004006249999 rfl
  have hInt7 : (0 : Int) * 625927517902321521513698960004006250000 < (1466717027945090162620171446975769109129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1466717027945090162620171446975769109128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P05LogPositive.lo = N3.frac (234071536625) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G035082P05LogPositive.hi = N3.frac (468143073251) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G035082P05LogValue.lo = N3.frac (234071536625) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G035082P05LogValue.hi = N3.frac (468143073251) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (234071536625 : Int) * 274877906944 = (234071536625 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G035082P05LogPositive.lo = q11EdgeS000G035082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (468143073251 : Int) * 549755813888 = (468143073251 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G035082P05LogPositive.hi = q11EdgeS000G035082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P05AtanMagnitude : Rat := ((38265989223450210877 : Rat) / 1559197452500000000)
def q11EdgeS000G035082P05AtanReduced : Rat := ((1559197452500000000 : Rat) / 38265989223450210877)
def q11EdgeS000G035082P05AtanRatio : Rat := ((1559197452500000000 : Rat) / 38265989223450210877)
def q11EdgeS000G035082P05AtanDown : Rat := ((44801029943 : Rat) / 1099511627776)
def q11EdgeS000G035082P05AtanUp : Rat := ((5600128743 : Rat) / 137438953472)
def q11EdgeS000G035082P05AtanIndex : Nat := 0
theorem q11EdgeS000G035082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P05AtanArgument = q11EdgeS000G035082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P05AtanArgument = N3.frac (38265989223450210877) (1559197452500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt5 : (0 : Int) * 1559197452500000000 ≤ (38265989223450210877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38265989223450210877 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P05AtanMagnitude = N3.frac (38265989223450210877) (1559197452500000000) := rfl
  have hInt8 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38265989223450210877 : Int) * 1559197452500000000 = (38265989223450210877 : Int) * 1559197452500000000 := rfl
  have hBridge11 : q11EdgeS000G035082P05AtanArgument = q11EdgeS000G035082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P05AtanMagnitude = q11EdgeS000G035082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P05AtanMagnitude = N3.frac (38265989223450210877) (1559197452500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt5 : (1 : Int) * 1559197452500000000 < (38265989223450210877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36706791770950210876 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1559197452500000000 * (38265989223450210877 : Int) = (1559197452500000000 : Int) * 1 * (38265989223450210877 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P05AtanMagnitude) = N3.frac (1559197452500000000) (38265989223450210877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P05AtanReduced = N3.frac (1559197452500000000) (38265989223450210877) := rfl
  have hInt14 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1559197452500000000 : Int) * 38265989223450210877 = (1559197452500000000 : Int) * 38265989223450210877 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P05AtanMagnitude) = q11EdgeS000G035082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P05AtanIndex_exact : atIdx q11EdgeS000G035082P05AtanReduced = q11EdgeS000G035082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P05AtanReduced = N3.frac (1559197452500000000) (38265989223450210877) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (38265989223450210877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38265989223450210876 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1559197452500000000 : Int) * 8 < (1 : Int) * 38265989223450210877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25792409603450210876 rfl
  have hBridge13 : q11EdgeS000G035082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P05AtanIndex]
theorem q11EdgeS000G035082P05AtanRatio_exact : (q11EdgeS000G035082P05AtanReduced - (q11EdgeS000G035082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P05AtanReduced * ((q11EdgeS000G035082P05AtanIndex : Rat) / 4)) = q11EdgeS000G035082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P05AtanReduced = N3.frac (1559197452500000000) (38265989223450210877) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1559197452500000000 : Int) * 1 - (0 : Int) * 38265989223450210877) * (38265989223450210877 : Int) = (1559197452500000000 : Int) * 38265989223450210877 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P05AtanReduced - ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1559197452500000000) (38265989223450210877) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1559197452500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 38265989223450210877 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P05AtanReduced * ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P05AtanReduced * ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1559197452500000000 : Int) * 1 * (38265989223450210877 : Int) = (1559197452500000000 : Int) * 38265989223450210877 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P05AtanReduced - ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P05AtanReduced * ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1559197452500000000) (38265989223450210877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P05AtanRatio = N3.frac (1559197452500000000) (38265989223450210877) := rfl
  have hInt35 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38265989223450210877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1559197452500000000 : Int) * 38265989223450210877 = (1559197452500000000 : Int) * 38265989223450210877 := rfl
  have hBridge38 : ((q11EdgeS000G035082P05AtanReduced - ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P05AtanReduced * ((q11EdgeS000G035082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P05AtanDown_exact : rdn q11EdgeS000G035082P05AtanRatio = q11EdgeS000G035082P05AtanDown := by
  have hBridge1 : q11EdgeS000G035082P05AtanRatio = N3.frac (1559197452500000000) (38265989223450210877) := rfl
  have hInt2 : 0 < (38265989223450210877 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44801029943 : Int) * 38265989223450210877 ≤ (1559197452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24159225369858709989 rfl
  have hInt4 : (1559197452500000000 : Int) * 1099511627776 < ((44801029943 : Int)+1) * 38265989223450210877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14106763853591500887 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P05AtanRatio) = N3.frac (44801029943) 1099511627776 := root129_rdn_cert (44801029943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44801029943 : Int) * 1099511627776 = (44801029943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P05AtanRatio) = q11EdgeS000G035082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P05AtanUp_exact : rup q11EdgeS000G035082P05AtanRatio = q11EdgeS000G035082P05AtanUp := by
  have hBridge1 : q11EdgeS000G035082P05AtanRatio = N3.frac (1559197452500000000) (38265989223450210877) := rfl
  have hInt2 : 0 < (38265989223450210877 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44801029944 : Int)-1) * 38265989223450210877 < (1559197452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24159225369858709988 rfl
  have hInt4 : (1559197452500000000 : Int) * 1099511627776 ≤ (44801029944 : Int) * 38265989223450210877 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14106763853591500888 rfl
  have hBridge5 : (rup q11EdgeS000G035082P05AtanRatio) = N3.frac (44801029944) 1099511627776 := root129_rup_cert (44801029944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P05AtanUp = N3.frac (5600128743) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44801029944 : Int) * 137438953472 = (5600128743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P05AtanRatio) = q11EdgeS000G035082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P05AtanH0 : Rat := ((8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G035082P05AtanH1 : Rat := ((2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G035082P05AtanH2 : Rat := ((1222974841968229940047867782060456739107608231392866237817756497437367892213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G035082P05AtanH3 : Rat := ((144502077395107797398824145463044809599077439374239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G035082P05AtanH4 : Rat := ((13280119825205338678518695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P05AtanP1 : Rat := ((2007132283953582583249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P05AtanP2 : Rat := ((4028580005288724864600525598009836015396001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P05AtanP3 : Rat := ((8085892987104894139913011165012409372230768597072478569284187249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P05AtanP4 : Rat := ((16229456859012102458035381520704778169494851713400105751793066161866066368708846792001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P05AtanP5 : Rat := ((32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P05AtanP6 : Rat := ((65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P05AtanH6_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 6 0 = q11EdgeS000G035082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P05AtanH5_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 5 1 = q11EdgeS000G035082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2007132283953582583249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH6)) = q11EdgeS000G035082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P05AtanDown ^ 2) 5 0 q11EdgeS000G035082P05AtanH6 q11EdgeS000G035082P05AtanH5 q11EdgeS000G035082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5636049353c83b12 : q11EdgeS000G035082P05AtanH4 = N3.frac (13280119825205338678518695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanH4_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 4 2 = q11EdgeS000G035082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH4 = N3.frac (13280119825205338678518695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5636049353c83b12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2007132283953582583249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2007132283953582583249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH5) = N3.frac (-2007132283953582583249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2007132283953582583249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280119825205338678518695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH5)) = N3.frac (13280119825205338678518695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280119825205338678518695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280119825205338678518695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH5)) = q11EdgeS000G035082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P05AtanDown ^ 2) 4 1 q11EdgeS000G035082P05AtanH5 q11EdgeS000G035082P05AtanH4 q11EdgeS000G035082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5d4c84440cd6d8a1 : q11EdgeS000G035082P05AtanH3 = N3.frac (144502077395107797398824145463044809599077439374239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanH3_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 3 3 = q11EdgeS000G035082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH3 = N3.frac (144502077395107797398824145463044809599077439374239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5d4c84440cd6d8a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P05AtanH4 = N3.frac (13280119825205338678518695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5636049353c83b12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2007132283953582583249 : Int) * (13280119825205338678518695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26654957235941643334378996552458478122840340055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH4) = N3.frac (-26654957235941643334378996552458478122840340055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26654957235941643334378996552458478122840340055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144502077395107797398824145463044809599077439374239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH4)) = N3.frac (144502077395107797398824145463044809599077439374239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144502077395107797398824145463044809599077439374239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144502077395107797398824145463044809599077439374239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH4)) = q11EdgeS000G035082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P05AtanDown ^ 2) 3 2 q11EdgeS000G035082P05AtanH4 q11EdgeS000G035082P05AtanH3 q11EdgeS000G035082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2ed4e9d03c9cac8 : q11EdgeS000G035082P05AtanH2 = N3.frac (1222974841968229940047867782060456739107608231392866237817756497437367892213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanH2_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 2 4 = q11EdgeS000G035082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH2 = N3.frac (1222974841968229940047867782060456739107608231392866237817756497437367892213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2ed4e9d03c9cac8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P05AtanH3 = N3.frac (144502077395107797398824145463044809599077439374239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5d4c84440cd6d8a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2007132283953582583249 : Int) * (144502077395107797398824145463044809599077439374239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-290034784638080070671477190877158472167621828387540032103320011683522511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH3) = N3.frac (-290034784638080070671477190877158472167621828387540032103320011683522511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-290034784638080070671477190877158472167621828387540032103320011683522511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222974841968229940047867782060456739107608231392866237817756497437367892213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH3)) = N3.frac (1222974841968229940047867782060456739107608231392866237817756497437367892213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222974841968229940047867782060456739107608231392866237817756497437367892213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222974841968229940047867782060456739107608231392866237817756497437367892213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH3)) = q11EdgeS000G035082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P05AtanDown ^ 2) 2 3 q11EdgeS000G035082P05AtanH3 q11EdgeS000G035082P05AtanH2 q11EdgeS000G035082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d686d2639d2fb87 : q11EdgeS000G035082P05AtanH1 = N3.frac (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanH1_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 1 5 = q11EdgeS000G035082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH1 = N3.frac (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d686d2639d2fb87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P05AtanH2 = N3.frac (1222974841968229940047867782060456739107608231392866237817756497437367892213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2ed4e9d03c9cac8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2007132283953582583249 : Int) * (1222974841968229940047867782060456739107608231392866237817756497437367892213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2454672287777465082089832236508021137119399569316199782106240061088120084316356135518642731340037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH2) = N3.frac (-2454672287777465082089832236508021137119399569316199782106240061088120084316356135518642731340037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2454672287777465082089832236508021137119399569316199782106240061088120084316356135518642731340037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH2)) = N3.frac (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH2)) = q11EdgeS000G035082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P05AtanDown ^ 2) 1 4 q11EdgeS000G035082P05AtanH2 q11EdgeS000G035082P05AtanH1 q11EdgeS000G035082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_856052d8a62e620e : q11EdgeS000G035082P05AtanH0 = N3.frac (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanH0_exact : hsum (-q11EdgeS000G035082P05AtanDown ^ 2) 0 6 = q11EdgeS000G035082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge8 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (-2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P05AtanH0 = N3.frac (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_856052d8a62e620e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P05AtanH1 = N3.frac (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d686d2639d2fb87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2007132283953582583249 : Int) * (2464610354200873680084160238389324671229004323752617749506726816973575663192323479141002567680405243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4946799009282847738363034174323576194042239743125584361491970283210169425168652793842077551722946185752182558459103574507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH1) = N3.frac (-4946799009282847738363034174323576194042239743125584361491970283210169425168652793842077551722946185752182558459103574507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4946799009282847738363034174323576194042239743125584361491970283210169425168652793842077551722946185752182558459103574507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH1)) = N3.frac (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P05AtanDown ^ 2)) * q11EdgeS000G035082P05AtanH1)) = q11EdgeS000G035082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P05AtanDown ^ 2) 0 5 q11EdgeS000G035082P05AtanH1 q11EdgeS000G035082P05AtanH0 q11EdgeS000G035082P05AtanH1_exact hBridge33
theorem q11EdgeS000G035082P05AtanP0_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_74e7846841482686 : q11EdgeS000G035082P05AtanP1 = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanP1_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP1 = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74e7846841482686
  have hBridge2 : q11EdgeS000G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge10 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2007132283953582583249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05AtanP0 * (q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2007132283953582583249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2007132283953582583249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P05AtanP0 * (q11EdgeS000G035082P05AtanDown ^ 2)) = q11EdgeS000G035082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05AtanDown ^ 2) 0 q11EdgeS000G035082P05AtanP0 q11EdgeS000G035082P05AtanP1 q11EdgeS000G035082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d190c3cc7a0d16cc : q11EdgeS000G035082P05AtanP2 = N3.frac (4028580005288724864600525598009836015396001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanP2_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP2 = N3.frac (4028580005288724864600525598009836015396001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d190c3cc7a0d16cc
  have hBridge2 : q11EdgeS000G035082P05AtanP1 = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74e7846841482686
  have hBridge3 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge10 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2007132283953582583249 : Int) * (2007132283953582583249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4028580005288724864600525598009836015396001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05AtanP1 * (q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (4028580005288724864600525598009836015396001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4028580005288724864600525598009836015396001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4028580005288724864600525598009836015396001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P05AtanP1 * (q11EdgeS000G035082P05AtanDown ^ 2)) = q11EdgeS000G035082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05AtanDown ^ 2) 1 q11EdgeS000G035082P05AtanP1 q11EdgeS000G035082P05AtanP2 q11EdgeS000G035082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18f9868b3170ee63 : q11EdgeS000G035082P05AtanP3 = N3.frac (8085892987104894139913011165012409372230768597072478569284187249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanP3_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP3 = N3.frac (8085892987104894139913011165012409372230768597072478569284187249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18f9868b3170ee63
  have hBridge2 : q11EdgeS000G035082P05AtanP2 = N3.frac (4028580005288724864600525598009836015396001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d190c3cc7a0d16cc
  have hBridge3 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge10 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4028580005288724864600525598009836015396001 : Int) * (2007132283953582583249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8085892987104894139913011165012409372230768597072478569284187249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05AtanP2 * (q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (8085892987104894139913011165012409372230768597072478569284187249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8085892987104894139913011165012409372230768597072478569284187249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8085892987104894139913011165012409372230768597072478569284187249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P05AtanP2 * (q11EdgeS000G035082P05AtanDown ^ 2)) = q11EdgeS000G035082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05AtanDown ^ 2) 2 q11EdgeS000G035082P05AtanP2 q11EdgeS000G035082P05AtanP3 q11EdgeS000G035082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a06025c5c9fbd388 : q11EdgeS000G035082P05AtanP4 = N3.frac (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanP4_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP4 = N3.frac (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a06025c5c9fbd388
  have hBridge2 : q11EdgeS000G035082P05AtanP3 = N3.frac (8085892987104894139913011165012409372230768597072478569284187249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18f9868b3170ee63
  have hBridge3 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge10 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8085892987104894139913011165012409372230768597072478569284187249 : Int) * (2007132283953582583249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05AtanP3 * (q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P05AtanP3 * (q11EdgeS000G035082P05AtanDown ^ 2)) = q11EdgeS000G035082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05AtanDown ^ 2) 3 q11EdgeS000G035082P05AtanP3 q11EdgeS000G035082P05AtanP4 q11EdgeS000G035082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1aaabb8393e9b30 : q11EdgeS000G035082P05AtanP5 = N3.frac (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanP5_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP5 = N3.frac (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1aaabb8393e9b30
  have hBridge2 : q11EdgeS000G035082P05AtanP4 = N3.frac (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a06025c5c9fbd388
  have hBridge3 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge10 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16229456859012102458035381520704778169494851713400105751793066161866066368708846792001 : Int) * (2007132283953582583249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05AtanP4 * (q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P05AtanP4 * (q11EdgeS000G035082P05AtanDown ^ 2)) = q11EdgeS000G035082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05AtanDown ^ 2) 4 q11EdgeS000G035082P05AtanP4 q11EdgeS000G035082P05AtanP5 q11EdgeS000G035082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_753f903bb3b0dad3 : q11EdgeS000G035082P05AtanP6 = N3.frac (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanP6_exact : (q11EdgeS000G035082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P05AtanP6 = N3.frac (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_753f903bb3b0dad3
  have hBridge2 : q11EdgeS000G035082P05AtanP5 = N3.frac (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1aaabb8393e9b30
  have hBridge3 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44801029943 : Int) * (44801029943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2007132283953582583249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P05AtanDown ^ 2) = (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanDown) := pow_two q11EdgeS000G035082P05AtanDown
  have hBridge10 : (q11EdgeS000G035082P05AtanDown ^ 2) = N3.frac (2007132283953582583249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32574666812755097727571429254516234904301703022227618216308114860940900575174720566153656292959080169791249 : Int) * (2007132283953582583249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P05AtanP5 * (q11EdgeS000G035082P05AtanDown ^ 2)) = N3.frac (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P05AtanP5 * (q11EdgeS000G035082P05AtanDown ^ 2)) = q11EdgeS000G035082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P05AtanDown ^ 2) 5 q11EdgeS000G035082P05AtanP5 q11EdgeS000G035082P05AtanP6 q11EdgeS000G035082P05AtanP5_exact hBridge19
def q11EdgeS000G035082P05AtanSeries : QI := ⟨((6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Rat) / (45045 * 2 ^ 520)), ((6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G035082P05AtanShifted : QI := ⟨((6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Rat) / (45045 * 2 ^ 520)), ((6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G035082P05AtanPositive : QI := ⟨((4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G035082P05AtanValue : QI := ⟨((1682332565365 : Rat) / 1099511627776), ((1682332565367 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_24a0452ff1c930ba : q11EdgeS000G035082P05AtanSeries.lo = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eafbf03afad80e8c : q11EdgeS000G035082P05AtanSeries.hi = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanSeries_exact : atser q11EdgeS000G035082P05AtanRatio = q11EdgeS000G035082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P05AtanRatio q11EdgeS000G035082P05AtanDown q11EdgeS000G035082P05AtanUp q11EdgeS000G035082P05AtanH0 q11EdgeS000G035082P05AtanP6 q11EdgeS000G035082P05AtanSeries
    q11EdgeS000G035082P05AtanDown_exact q11EdgeS000G035082P05AtanUp_exact q11EdgeS000G035082P05AtanH0_exact q11EdgeS000G035082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05AtanDown = N3.frac (44801029943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P05AtanUp = N3.frac (5600128743) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G035082P05AtanH0 = N3.frac (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_856052d8a62e620e
  have hBridge7 : q11EdgeS000G035082P05AtanP6 = N3.frac (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_753f903bb3b0dad3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44801029943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44801029943 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44801029943 : Int) * (8942549028561855415419396896816112568358388332410133887596742700130133840863186086597879071563954639739652308327110960973333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (400635406795345246693841104277259940539882790035528245654860666017796796201109196832052571285429771654469940789771966401249796157510019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanH0) = N3.frac (400635406795345246693841104277259940539882790035528245654860666017796796201109196832052571285429771654469940789771966401249796157510019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44801029943 : Int) * (65381665398912107749611030319041171783724005287645037366556737057446159128343880395026620641078806770479522037351895754494188001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) = N3.frac (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) / (13 : Rat)) = N3.frac (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((400635406795345246693841104277259940539882790035528245654860666017796796201109196832052571285429771654469940789771966401249796157510019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanH0) - ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) / (13 : Rat))) = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((400635406795345246693841104277259940539882790035528245654860666017796796201109196832052571285429771654469940789771966401249796157510019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2929165949259868378915566115926444380132425880939675647014462243719023086219276965578398299623073477946964195263730646124908693452272313943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6296400337847140663539025590002535008552185983673710740217596293826220932765415590689823476778048487111417744307701816112633449793018772215716443850384883117967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanH0) + ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) / (13 : Rat))) = N3.frac (6296400337847140663539025590002535008552185983673710740217596293826220932765415590689823476778048487111417744307701816112633449793018772215716443850384883117967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5600128743 : Int) * 1099511627776 - (44801029943 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P05AtanUp - q11EdgeS000G035082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6296400337847140663539025590002535008552185983673710740217596293826220932765415590689823476778048487111417744307701816112633449793018772215716443850384883117967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanH0) + ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P05AtanUp - q11EdgeS000G035082P05AtanDown)) = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P05AtanSeries.lo = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24a0452ff1c930ba
  have hBridge52 : q11EdgeS000G035082P05AtanSeries.hi = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eafbf03afad80e8c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanH0) - ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) / (13 : Rat))) = q11EdgeS000G035082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanH0) + ((q11EdgeS000G035082P05AtanDown * q11EdgeS000G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P05AtanUp - q11EdgeS000G035082P05AtanDown)) = q11EdgeS000G035082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_daca910eef584396 : q11EdgeS000G035082P05AtanShifted.lo = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f53f94fc6137aefa : q11EdgeS000G035082P05AtanShifted.hi = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanShifted_exact : atanS q11EdgeS000G035082P05AtanReduced = q11EdgeS000G035082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P05AtanReduced q11EdgeS000G035082P05AtanRatio q11EdgeS000G035082P05AtanIndex q11EdgeS000G035082P05AtanSeries q11EdgeS000G035082P05AtanShifted
    q11EdgeS000G035082P05AtanIndex_exact q11EdgeS000G035082P05AtanRatio_exact q11EdgeS000G035082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05AtanSeries.lo = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24a0452ff1c930ba
  have hBridge5 : q11EdgeS000G035082P05AtanSeries.hi = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eafbf03afad80e8c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P05AtanSeries.lo) = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P05AtanSeries.hi) = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P05AtanShifted.lo = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daca910eef584396
  have hBridge17 : q11EdgeS000G035082P05AtanShifted.hi = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f53f94fc6137aefa
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P05AtanSeries.lo) = q11EdgeS000G035082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P05AtanSeries.hi) = q11EdgeS000G035082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e954e6c791a9cb9 : q11EdgeS000G035082P05AtanPositive.lo = N3.frac (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_978c715e00fbdf2e : q11EdgeS000G035082P05AtanPositive.hi = N3.frac (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P05AtanPositive_exact : atanP q11EdgeS000G035082P05AtanMagnitude = q11EdgeS000G035082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P05AtanMagnitude q11EdgeS000G035082P05AtanReduced q11EdgeS000G035082P05AtanShifted q11EdgeS000G035082P05AtanPositive
    q11EdgeS000G035082P05AtanReduced_exact q11EdgeS000G035082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05AtanMagnitude = N3.frac (38265989223450210877) (1559197452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt7 : (1 : Int) * 1559197452500000000 < (38265989223450210877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36706791770950210876 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P05AtanShifted.lo = N3.frac (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daca910eef584396
  have hBridge24 : q11EdgeS000G035082P05AtanShifted.hi = N3.frac (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f53f94fc6137aefa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6296400337987759826988009460065119055768219159916156343553939919316671658011740460664959819136367675523912740148596220224997211121344226280189984662006724095887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P05AtanShifted.hi) = N3.frac (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6296400337847140643239905561631647142667312800303451185899884938914268698955192241716993489278459115653117527919802613940171576615365394570099198226137747492977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P05AtanShifted.lo) = N3.frac (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P05AtanPositive.lo = N3.frac (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e954e6c791a9cb9
  have hBridge46 : q11EdgeS000G035082P05AtanPositive.hi = N3.frac (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_978c715e00fbdf2e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P05AtanShifted.hi) = q11EdgeS000G035082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P05AtanShifted.lo) = q11EdgeS000G035082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P05AtanValue_exact : atanI q11EdgeS000G035082P05AtanArgument = q11EdgeS000G035082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P05AtanArgument q11EdgeS000G035082P05AtanMagnitude q11EdgeS000G035082P05AtanPositive q11EdgeS000G035082P05AtanValue
    q11EdgeS000G035082P05AtanMagnitude_exact q11EdgeS000G035082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05AtanArgument = N3.frac (38265989223450210877) (1559197452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt7 : (0 : Int) * 1559197452500000000 ≤ (38265989223450210877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38265989223450210877 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P05AtanPositive.lo = N3.frac (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e954e6c791a9cb9
  have hBridge10 : q11EdgeS000G035082P05AtanPositive.hi = N3.frac (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_978c715e00fbdf2e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682332565365 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 522296472161543633237583510874980630973801448208913172046814362853182220601325865291532383585784999983857710675613948595838253531272833972112790447486285760112748749737951232 rfl
  have hInt13 : (4512180289929088219860941811738219479903491025220845830537480401809959228375473723224492189083427488693256829353840863094673307174257205781093644397744650127527264250384280557 : Int) * 1099511627776 < ((1682332565365 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2426701126492090577457299086997003445258171371071283896798682830664624716579645441202805642590622055193376103054904919376365572890915316629630880057782552639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P05AtanPositive.lo) = N3.frac (1682332565365) 1099511627776 := root129_rdn_cert (1682332565365 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682332565367 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 522296914077231040634088293132972859784071323396723741322705652290840169516027310446694568392652170410994679844896564737415513559881120483503338508987655865878453218101428223 rfl
  have hInt17 : (4512180289931770317954378356632150491096371763733824547413201556273532511370163325794940078632649998116330539981640501029495512057309115606147740358542667002875421995000468499 : Int) * 1099511627776 ≤ (1682332565367 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2426700684576403170060794304739011216447901495883473327522791541226966767664943996047643457783754884766239133885622303234788312862307030118240331996281182534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G035082P05AtanPositive.hi) = N3.frac (1682332565367) 1099511627776 := root129_rup_cert (1682332565367 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P05AtanValue.lo = N3.frac (1682332565365) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G035082P05AtanValue.hi = N3.frac (1682332565367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682332565365 : Int) * 1099511627776 = (1682332565365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P05AtanPositive.lo) = q11EdgeS000G035082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682332565367 : Int) * 1099511627776 = (1682332565367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P05AtanPositive.hi) = q11EdgeS000G035082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P05 : EV := ⟨⟨((-430417815287 : Rat) / 549755813888), ((-860835630571 : Rat) / 1099511627776)⟩, ⟨((234071536625 : Rat) / 549755813888), ((468143073251 : Rat) / 1099511627776)⟩, ⟨((1682332565365 : Rat) / 1099511627776), ((1682332565367 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G035082P05AtU_exact : edge q11EdgeS000G035082P05U q11EdgeS000G035082Y = q11EdgeS000G035082P05 := by
  refine q11Edge082_exact q11EdgeS000G035082P05U q11EdgeS000G035082Y q11EdgeS000G035082P05LogArgument q11EdgeS000G035082P05AtanArgument q11EdgeS000G035082P05LogValue q11EdgeS000G035082P05AtanValue q11EdgeS000G035082P05
    q11EdgeS000G035082P05LogArgument_exact q11EdgeS000G035082P05AtanArgument_exact q11EdgeS000G035082P05LogValue_exact q11EdgeS000G035082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P05U = N3.frac (38265989223450210877) (25018543480832802500) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (25018543480832802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25018543480832802499 rfl
  have hInt18 : (0 : Int) * 25018543480832802500 ≤ (38265989223450210877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38265989223450210877 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P05LogValue.lo = N3.frac (234071536625) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G035082P05LogValue.hi = N3.frac (468143073251) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (234071536625 : Int) * (549755813888 : Int) = (234071536625 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) = N3.frac (234071536625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (468143073251 : Int) * (1099511627776 : Int) = (468143073251 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) = N3.frac (468143073251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P05AtanValue.lo = N3.frac (1682332565365) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G035082P05AtanValue.hi = N3.frac (1682332565367) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((234071536625 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315684277263 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) - (1 : Rat)) = N3.frac (-315684277263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38265989223450210877 : Int) * (-315684277263 : Int) * (13754089733597553866435461120000 : Int) = (-12079971151758626431970686389651 : Int) * 25018543480832802500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) - (1 : Rat))) = N3.frac (-12079971151758626431970686389651) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (1682332565365 : Int) * (171926121669969423330443264 : Int) = (16394304063593110829140625 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.lo) = N3.frac (16394304063593110829140625) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12079971151758626431970686389651 : Int) * 171926121669969423330443264 + (16394304063593110829140625 : Int) * 13754089733597553866435461120000) * (13754089733597553866435461120000 : Int) = (-10768426826671177565639436389651 : Int) * 13754089733597553866435461120000 * 171926121669969423330443264 := rfl
  have hBridge57 : ((q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.lo)) = N3.frac (-10768426826671177565639436389651) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((468143073251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631368554525 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) - (1 : Rat)) = N3.frac (-631368554525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1100327178687804309314836889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38265989223450210877 : Int) * (-631368554525 : Int) * (1100327178687804309314836889600 : Int) = (-966397692139159474988716902737 : Int) * 25018543480832802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) - (1 : Rat))) = N3.frac (-966397692139159474988716902737) (1100327178687804309314836889600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (1682332565367 : Int) * (171926121669969423330443264 : Int) = (16394304063612600797296875 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.hi) = N3.frac (16394304063612600797296875) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1100327178687804309314836889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1100327178687804309314836889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-966397692139159474988716902737 : Int) * 171926121669969423330443264 + (16394304063612600797296875 : Int) * 1100327178687804309314836889600) * (1100327178687804309314836889600 : Int) = (-861474146132038829886016902737 : Int) * 1100327178687804309314836889600 * 171926121669969423330443264 := rfl
  have hBridge77 : ((q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.hi)) = N3.frac (-861474146132038829886016902737) (1100327178687804309314836889600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13754089733597553866435461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-860835630574 : Int) * 13754089733597553866435461120000 ≤ (-10768426826671177565639436389651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12857299457952155825280672333824 rfl
  have hInt80 : (-10768426826671177565639436389651 : Int) * 1099511627776 < ((-860835630574 : Int)+1) * 13754089733597553866435461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896790275645398041154788786175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.lo))) = N3.frac (-860835630574) 1099511627776 := root129_rdn_cert (-860835630574 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1100327178687804309314836889600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-860835630571 : Int)-1) * 1100327178687804309314836889600 < (-861474146132038829886016902737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648034061563745864734409228287 rfl
  have hInt84 : (-861474146132038829886016902737 : Int) * 1099511627776 ≤ (-860835630571 : Int) * 1100327178687804309314836889600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452293117124058444580427661312 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.hi))) = N3.frac (-860835630571) 1099511627776 := root129_rup_cert (-860835630571 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P05.g.lo = N3.frac (-430417815287) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-860835630574 : Int) * 549755813888 = (-430417815287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.lo))) = q11EdgeS000G035082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P05.g.hi = N3.frac (-860835630571) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-860835630571 : Int) * 1099511627776 = (-860835630571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P05AtanValue.hi))) = q11EdgeS000G035082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P05.l.lo = N3.frac (234071536625) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (234071536625 : Int) * 549755813888 = (234071536625 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.lo) = q11EdgeS000G035082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P05.l.hi = N3.frac (468143073251) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (468143073251 : Int) * 1099511627776 = (468143073251 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P05LogValue.hi) = q11EdgeS000G035082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P05.a.lo = N3.frac (1682332565365) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682332565365 : Int) * 1099511627776 = (1682332565365 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G035082P05AtanValue.lo = q11EdgeS000G035082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P05.a.hi = N3.frac (1682332565367) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682332565367 : Int) * 1099511627776 = (1682332565367 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G035082P05AtanValue.hi = q11EdgeS000G035082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P05_exact : edge (q11EdgeS000G035082X - pinnedEdge 5) q11EdgeS000G035082Y = q11EdgeS000G035082P05 := by
  rw [q11EdgeS000G035082P05U_exact]
  exact q11EdgeS000G035082P05AtU_exact

end Li2Lean.P0.Q11Data
end
