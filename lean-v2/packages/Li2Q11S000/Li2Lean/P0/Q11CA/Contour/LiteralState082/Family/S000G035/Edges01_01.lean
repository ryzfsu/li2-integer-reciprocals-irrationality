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
def q11EdgeS000G035082P01U : Rat := ((50775260963866612127 : Rat) / 25018543480832802500)
def q11EdgeS000G035082P01LogArgument : Rat := ((2580558222644639090930252013180663464129 : Rat) / 625927517902321521513698960004006250000)
def q11EdgeS000G035082P01AtanArgument : Rat := ((50775260963866612127 : Rat) / 1559197452500000000)
theorem q11EdgeS000G035082P01U_exact : q11EdgeS000G035082X - pinnedEdge 1 = q11EdgeS000G035082P01U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (12 : Int) * 50037086961665605000) * (25018543480832802500 : Int) = (50775260963866612127 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 1) = N3.frac (50775260963866612127) (25018543480832802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P01U = N3.frac (50775260963866612127) (25018543480832802500) := rfl
  have hInt9 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50775260963866612127 : Int) * 25018543480832802500 = (50775260963866612127 : Int) * 25018543480832802500 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 1) = q11EdgeS000G035082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P01LogArgument_exact : q11EdgeS000G035082P01U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P01LogArgument := by
  have hBridge1 : q11EdgeS000G035082P01U = N3.frac (50775260963866612127) (25018543480832802500) := rfl
  have hInt2 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50775260963866612127 : Int) * (50775260963866612127 : Int) * (625927517902321521513698960004006250000 : Int) = (2578127125948756601174002013180663464129 : Int) * 25018543480832802500 * 25018543480832802500 := rfl
  have hBridge6 : (q11EdgeS000G035082P01U * q11EdgeS000G035082P01U) = N3.frac (2578127125948756601174002013180663464129) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01U ^ 2) = (q11EdgeS000G035082P01U * q11EdgeS000G035082P01U) := pow_two q11EdgeS000G035082P01U
  have hBridge8 : (q11EdgeS000G035082P01U ^ 2) = N3.frac (2578127125948756601174002013180663464129) (625927517902321521513698960004006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2578127125948756601174002013180663464129 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 625927517902321521513698960004006250000) * (625927517902321521513698960004006250000 : Int) = (2580558222644639090930252013180663464129 : Int) * 625927517902321521513698960004006250000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P01U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (2580558222644639090930252013180663464129) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P01LogArgument = N3.frac (2580558222644639090930252013180663464129) (625927517902321521513698960004006250000) := rfl
  have hInt23 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2580558222644639090930252013180663464129 : Int) * 625927517902321521513698960004006250000 = (2580558222644639090930252013180663464129 : Int) * 625927517902321521513698960004006250000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P01U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P01AtanArgument_exact : q11EdgeS000G035082P01U / q11EdgeS000G035082Y = q11EdgeS000G035082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P01U = N3.frac (50775260963866612127) (25018543480832802500) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50775260963866612127 : Int) * 10007417392333121 * (1559197452500000000 : Int) = (50775260963866612127 : Int) * 25018543480832802500 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P01U / q11EdgeS000G035082Y) = N3.frac (50775260963866612127) (1559197452500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P01AtanArgument = N3.frac (50775260963866612127) (1559197452500000000) := rfl
  have hInt10 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50775260963866612127 : Int) * 1559197452500000000 = (50775260963866612127 : Int) * 1559197452500000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P01U / q11EdgeS000G035082Y) = q11EdgeS000G035082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P01LogK : Int := 2
def q11EdgeS000G035082P01LogDown : Rat := ((70828732431 : Rat) / 68719476736)
def q11EdgeS000G035082P01LogUp : Rat := ((1133259718897 : Rat) / 1099511627776)
def q11EdgeS000G035082P01LogY : Rat := ((2109255695 : Rat) / 139548209167)
theorem q11EdgeS000G035082P01LogK_exact : logRed q11EdgeS000G035082P01LogArgument = q11EdgeS000G035082P01LogK := by
  have hBridge1 : q11EdgeS000G035082P01LogArgument = N3.frac (2580558222644639090930252013180663464129) (625927517902321521513698960004006250000) := rfl
  have hInt2 : (625927517902321521513698960004006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-157619679434912259355303710675953028031 : Int) * 2580558222644639090930252013180663464129 + (649830448706761285250462052354686458800 : Int) * 625927517902321521513698960004006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P01LogArgument.num = (2580558222644639090930252013180663464129 : Int) ∧ q11EdgeS000G035082P01LogArgument.den = (625927517902321521513698960004006250000 : Nat) := N3.canonical hInt2 (-157619679434912259355303710675953028031) (649830448706761285250462052354686458800) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2580558222644639090930252013180663464129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2580558222644639090930252013180663464129 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2580558222644639090930252013180663464129 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2580558222644639090930252013180663464129 : Int) * 1 * (2503710071609286086054795840016025000000 : Int) = (2580558222644639090930252013180663464129 : Int) * 625927517902321521513698960004006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P01LogArgument / pow2z (2 : Int)) = N3.frac (2580558222644639090930252013180663464129) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2580558222644639090930252013180663464129 : Int) * 3 ≤ (4 : Int) * 2503710071609286086054795840016025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2273165618503227071428427320522109607613 rfl
  have hBridge42 : (q11EdgeS000G035082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt45 : (2 : Int) * 2503710071609286086054795840016025000000 ≤ (2580558222644639090930252013180663464129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2734254524715345100681164359509940392387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2580558222644639090930252013180663464129 : Int) - (Nat.log2 625927517902321521513698960004006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G035082P01LogDown_exact : rdn (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK) = q11EdgeS000G035082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogArgument = N3.frac (2580558222644639090930252013180663464129) (625927517902321521513698960004006250000) := rfl
  have hInt10 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2580558222644639090930252013180663464129 : Int) * 1 * (2503710071609286086054795840016025000000 : Int) = (2580558222644639090930252013180663464129 : Int) * 625927517902321521513698960004006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK) = N3.frac (2580558222644639090930252013180663464129) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2503710071609286086054795840016025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133259718896 : Int) * 2503710071609286086054795840016025000000 ≤ (2580558222644639090930252013180663464129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1724970243060269784941612976819376047104 rfl
  have hInt18 : (2580558222644639090930252013180663464129 : Int) * 1099511627776 < ((1133259718896 : Int)+1) * 2503710071609286086054795840016025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778739828549016301113182863196648952895 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK)) = N3.frac (1133259718896) 1099511627776 := root129_rdn_cert (1133259718896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P01LogDown = N3.frac (70828732431) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133259718896 : Int) * 68719476736 = (70828732431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK)) = q11EdgeS000G035082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P01LogUp_exact : rup (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK) = q11EdgeS000G035082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogArgument = N3.frac (2580558222644639090930252013180663464129) (625927517902321521513698960004006250000) := rfl
  have hInt10 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2580558222644639090930252013180663464129 : Int) * 1 * (2503710071609286086054795840016025000000 : Int) = (2580558222644639090930252013180663464129 : Int) * 625927517902321521513698960004006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK) = N3.frac (2580558222644639090930252013180663464129) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2503710071609286086054795840016025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133259718897 : Int)-1) * 2503710071609286086054795840016025000000 < (2580558222644639090930252013180663464129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724970243060269784941612976819376047103 rfl
  have hInt18 : (2580558222644639090930252013180663464129 : Int) * 1099511627776 ≤ (1133259718897 : Int) * 2503710071609286086054795840016025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778739828549016301113182863196648952896 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK)) = N3.frac (1133259718897) 1099511627776 := root129_rup_cert (1133259718897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P01LogUp = N3.frac (1133259718897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133259718897 : Int) * 1099511627776 = (1133259718897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P01LogArgument / pow2z q11EdgeS000G035082P01LogK)) = q11EdgeS000G035082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P01LogY_exact : logCoordinate q11EdgeS000G035082P01LogDown = q11EdgeS000G035082P01LogY := by
  have hBridge1 : q11EdgeS000G035082P01LogDown = N3.frac (70828732431) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70828732431 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (2109255695 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P01LogDown - (1 : Rat)) = N3.frac (2109255695) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70828732431 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139548209167 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P01LogDown + (1 : Rat)) = N3.frac (139548209167) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2109255695 : Int) * 68719476736 * (139548209167 : Int) = (2109255695 : Int) * 68719476736 * (139548209167 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P01LogDown - (1 : Rat)) / (q11EdgeS000G035082P01LogDown + (1 : Rat))) = N3.frac (2109255695) (139548209167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P01LogDown = ((q11EdgeS000G035082P01LogDown - (1 : Rat)) / (q11EdgeS000G035082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P01LogDown = N3.frac (2109255695) (139548209167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt23 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2109255695 : Int) * 139548209167 = (2109255695 : Int) * 139548209167 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P01LogDown = q11EdgeS000G035082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P01LogH0 : Rat := ((1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932 : Rat) / 1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157)
def q11EdgeS000G035082P01LogH1 : Rat := ((33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631 : Rat) / 99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413)
def q11EdgeS000G035082P01LogH2 : Rat := ((5118582613919049547078344848879818821462945975922823306283479185482592 : Rat) / 25588736613580303537029033763609353412619058490778202130737912178188585)
def q11EdgeS000G035082P01LogH3 : Rat := ((37549956868578978321819535170819487275107442479 : Rat) / 262802991622181069609211657679836730416436974453)
def q11EdgeS000G035082P01LogH4 : Rat := ((214250770135166620570004 : Rat) / 1927896565489961500555011)
def q11EdgeS000G035082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P01LogP1 : Rat := ((4448959586889933025 : Rat) / 19473702681716782833889)
def q11EdgeS000G035082P01LogP2 : Rat := ((19793241405779843521735436088985650625 : Rat) / 379225096135903419349511771543775945766864321)
def q11EdgeS000G035082P01LogP3 : Rat := ((88059331107871009840405776373307729252905810492299390625 : Rat) / 7384916771596047196833775977953637348519208799647388782319743774369)
def q11EdgeS000G035082P01LogP4 : Rat := ((391772405347477636193277858022876816382979200694734211074541017154562890625 : Rat) / 143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041)
def q11EdgeS000G035082P01LogP5 : Rat := ((1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625 : Rat) / 2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449)
def q11EdgeS000G035082P01LogP6 : Rat := ((7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625 : Rat) / 54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161)
theorem q11EdgeS000G035082P01LogH6_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 6 0 = q11EdgeS000G035082P01LogH6 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P01LogH5_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 5 1 = q11EdgeS000G035082P01LogH5 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448959586889933025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19473702681716782833889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH6)) = q11EdgeS000G035082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 5 0 q11EdgeS000G035082P01LogH6 q11EdgeS000G035082P01LogH5 q11EdgeS000G035082P01LogH6_exact hBridge32
theorem q11EdgeS000G035082P01LogH4_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 4 2 = q11EdgeS000G035082P01LogH4 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH4 = N3.frac (214250770135166620570004) (1927896565489961500555011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214210729498884611172779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448959586889933025 : Int) * (1 : Int) * (214210729498884611172779 : Int) = (4448959586889933025 : Int) * 19473702681716782833889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH5) = N3.frac (4448959586889933025) (214210729498884611172779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214210729498884611172779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1927896565489961500555011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214210729498884611172779 + (4448959586889933025 : Int) * 9) * (1927896565489961500555011 : Int) = (214250770135166620570004 : Int) * 9 * 214210729498884611172779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH5)) = N3.frac (214250770135166620570004) (1927896565489961500555011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1927896565489961500555011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1927896565489961500555011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214250770135166620570004 : Int) * 1927896565489961500555011 = (214250770135166620570004 : Int) * 1927896565489961500555011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH5)) = q11EdgeS000G035082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 4 1 q11EdgeS000G035082P01LogH5 q11EdgeS000G035082P01LogH4 q11EdgeS000G035082P01LogH5_exact hBridge32
theorem q11EdgeS000G035082P01LogH3_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 3 3 = q11EdgeS000G035082P01LogH3 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH3 = N3.frac (37549956868578978321819535170819487275107442479) (262802991622181069609211657679836730416436974453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P01LogH4 = N3.frac (214250770135166620570004) (1927896565489961500555011) := rfl
  have hInt19 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1927896565489961500555011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37543284517454438515601665382833818630919567779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448959586889933025 : Int) * (214250770135166620570004 : Int) * (37543284517454438515601665382833818630919567779 : Int) = (953193017791400888267112569381234883982100 : Int) * 19473702681716782833889 * 1927896565489961500555011 := rfl
  have hBridge23 : ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH4) = N3.frac (953193017791400888267112569381234883982100) (37543284517454438515601665382833818630919567779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37543284517454438515601665382833818630919567779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (262802991622181069609211657679836730416436974453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37543284517454438515601665382833818630919567779 + (953193017791400888267112569381234883982100 : Int) * 7) * (262802991622181069609211657679836730416436974453 : Int) = (37549956868578978321819535170819487275107442479 : Int) * 7 * 37543284517454438515601665382833818630919567779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH4)) = N3.frac (37549956868578978321819535170819487275107442479) (262802991622181069609211657679836730416436974453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262802991622181069609211657679836730416436974453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (262802991622181069609211657679836730416436974453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37549956868578978321819535170819487275107442479 : Int) * 262802991622181069609211657679836730416436974453 = (37549956868578978321819535170819487275107442479 : Int) * 262802991622181069609211657679836730416436974453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH4)) = q11EdgeS000G035082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 3 2 q11EdgeS000G035082P01LogH4 q11EdgeS000G035082P01LogH3 q11EdgeS000G035082P01LogH4_exact hBridge32
theorem q11EdgeS000G035082P01LogH2_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 2 4 = q11EdgeS000G035082P01LogH2 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH2 = N3.frac (5118582613919049547078344848879818821462945975922823306283479185482592) (25588736613580303537029033763609353412619058490778202130737912178188585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P01LogH3 = N3.frac (37549956868578978321819535170819487275107442479) (262802991622181069609211657679836730416436974453) := rfl
  have hInt19 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262802991622181069609211657679836730416436974453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5117747322716060707405806752721870682523811698155640426147582435637717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448959586889933025 : Int) * (37549956868578978321819535170819487275107442479 : Int) * (5117747322716060707405806752721870682523811698155640426147582435637717 : Int) = (167058240597767934507619231589627787826855553436576027179349968975 : Int) * 19473702681716782833889 * 262802991622181069609211657679836730416436974453 := rfl
  have hBridge23 : ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH3) = N3.frac (167058240597767934507619231589627787826855553436576027179349968975) (5117747322716060707405806752721870682523811698155640426147582435637717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5117747322716060707405806752721870682523811698155640426147582435637717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25588736613580303537029033763609353412619058490778202130737912178188585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5117747322716060707405806752721870682523811698155640426147582435637717 + (167058240597767934507619231589627787826855553436576027179349968975 : Int) * 5) * (25588736613580303537029033763609353412619058490778202130737912178188585 : Int) = (5118582613919049547078344848879818821462945975922823306283479185482592 : Int) * 5 * 5117747322716060707405806752721870682523811698155640426147582435637717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH3)) = N3.frac (5118582613919049547078344848879818821462945975922823306283479185482592) (25588736613580303537029033763609353412619058490778202130737912178188585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25588736613580303537029033763609353412619058490778202130737912178188585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25588736613580303537029033763609353412619058490778202130737912178188585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5118582613919049547078344848879818821462945975922823306283479185482592 : Int) * 25588736613580303537029033763609353412619058490778202130737912178188585 = (5118582613919049547078344848879818821462945975922823306283479185482592 : Int) * 25588736613580303537029033763609353412619058490778202130737912178188585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH3)) = q11EdgeS000G035082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 2 3 q11EdgeS000G035082P01LogH3 q11EdgeS000G035082P01LogH2 q11EdgeS000G035082P01LogH3_exact hBridge32
theorem q11EdgeS000G035082P01LogH1_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 1 5 = q11EdgeS000G035082P01LogH1 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH1 = N3.frac (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631) (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P01LogH2 = N3.frac (5118582613919049547078344848879818821462945975922823306283479185482592) (25588736613580303537029033763609353412619058490778202130737912178188585) := rfl
  have hInt19 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25588736613580303537029033763609353412619058490778202130737912178188585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448959586889933025 : Int) * (5118582613919049547078344848879818821462945975922823306283479185482592 : Int) * (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) = (4554473438296657643960109495398780530209516213723684876487734813437121570717594236680160 : Int) * 19473702681716782833889 * 25588736613580303537029033763609353412619058490778202130737912178188585 := rfl
  have hBridge23 : ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH2) = N3.frac (4554473438296657643960109495398780530209516213723684876487734813437121570717594236680160) (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 + (4554473438296657643960109495398780530209516213723684876487734813437121570717594236680160 : Int) * 3) * (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) = (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631 : Int) * 3 * 99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH2)) = N3.frac (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631) (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631 : Int) * 99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 = (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631 : Int) * 99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH2)) = q11EdgeS000G035082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 1 4 q11EdgeS000G035082P01LogH2 q11EdgeS000G035082P01LogH1 q11EdgeS000G035082P01LogH2_exact hBridge32
theorem q11EdgeS000G035082P01LogH0_exact : hsum (q11EdgeS000G035082P01LogY ^ 2) 0 6 = q11EdgeS000G035082P01LogH0 := by
  have hBridge1 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt2 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge6 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge8 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P01LogH0 = N3.frac (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932) (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P01LogH1 = N3.frac (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631) (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413) := rfl
  have hInt19 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448959586889933025 : Int) * (33225051061013175667201118820760963237646718464467544384099277067410262201831357840301410631 : Int) * (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) = (147816909442802108953403278353918188166266201009928820017925901472788085758524629776324158778786660040612988775 : Int) * 19473702681716782833889 * 99661489762724637028671476133796693371349526844761462097668367997790475240781920738194191413 := rfl
  have hBridge23 : ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH1) = N3.frac (147816909442802108953403278353918188166266201009928820017925901472788085758524629776324158778786660040612988775) (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 + (147816909442802108953403278353918188166266201009928820017925901472788085758524629776324158778786660040612988775 : Int) * 1) * (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) = (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932 : Int) * 1 * 1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH1)) = N3.frac (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932) (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932 : Int) * 1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 = (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932 : Int) * 1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P01LogY ^ 2) * q11EdgeS000G035082P01LogH1)) = q11EdgeS000G035082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 0 5 q11EdgeS000G035082P01LogH1 q11EdgeS000G035082P01LogH0 q11EdgeS000G035082P01LogH1_exact hBridge32
theorem q11EdgeS000G035082P01LogP0_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P01LogP0 := by
  have hBridge1 : q11EdgeS000G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P01LogP1_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P01LogP1 := by
  have hBridge1 : q11EdgeS000G035082P01LogP1 = N3.frac (4448959586889933025) (19473702681716782833889) := rfl
  have hBridge2 : q11EdgeS000G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt4 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge8 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge10 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4448959586889933025 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 1 * 19473702681716782833889 := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogP0 * (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4448959586889933025 : Int) * 19473702681716782833889 = (4448959586889933025 : Int) * 19473702681716782833889 := rfl
  have hBridge19 : (q11EdgeS000G035082P01LogP0 * (q11EdgeS000G035082P01LogY ^ 2)) = q11EdgeS000G035082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 0 q11EdgeS000G035082P01LogP0 q11EdgeS000G035082P01LogP1 q11EdgeS000G035082P01LogP0_exact hBridge19
theorem q11EdgeS000G035082P01LogP2_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P01LogP2 := by
  have hBridge1 : q11EdgeS000G035082P01LogP2 = N3.frac (19793241405779843521735436088985650625) (379225096135903419349511771543775945766864321) := rfl
  have hBridge2 : q11EdgeS000G035082P01LogP1 = N3.frac (4448959586889933025) (19473702681716782833889) := rfl
  have hBridge3 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt4 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge8 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge10 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge9.trans hBridge8
  have hInt11 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (379225096135903419349511771543775945766864321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4448959586889933025 : Int) * (4448959586889933025 : Int) * (379225096135903419349511771543775945766864321 : Int) = (19793241405779843521735436088985650625 : Int) * 19473702681716782833889 * 19473702681716782833889 := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogP1 * (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (19793241405779843521735436088985650625) (379225096135903419349511771543775945766864321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (379225096135903419349511771543775945766864321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (379225096135903419349511771543775945766864321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19793241405779843521735436088985650625 : Int) * 379225096135903419349511771543775945766864321 = (19793241405779843521735436088985650625 : Int) * 379225096135903419349511771543775945766864321 := rfl
  have hBridge19 : (q11EdgeS000G035082P01LogP1 * (q11EdgeS000G035082P01LogY ^ 2)) = q11EdgeS000G035082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 1 q11EdgeS000G035082P01LogP1 q11EdgeS000G035082P01LogP2 q11EdgeS000G035082P01LogP1_exact hBridge19
theorem q11EdgeS000G035082P01LogP3_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P01LogP3 := by
  have hBridge1 : q11EdgeS000G035082P01LogP3 = N3.frac (88059331107871009840405776373307729252905810492299390625) (7384916771596047196833775977953637348519208799647388782319743774369) := rfl
  have hBridge2 : q11EdgeS000G035082P01LogP2 = N3.frac (19793241405779843521735436088985650625) (379225096135903419349511771543775945766864321) := rfl
  have hBridge3 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt4 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge8 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge10 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge9.trans hBridge8
  have hInt11 : (379225096135903419349511771543775945766864321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7384916771596047196833775977953637348519208799647388782319743774369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19793241405779843521735436088985650625 : Int) * (4448959586889933025 : Int) * (7384916771596047196833775977953637348519208799647388782319743774369 : Int) = (88059331107871009840405776373307729252905810492299390625 : Int) * 379225096135903419349511771543775945766864321 * 19473702681716782833889 := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogP2 * (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (88059331107871009840405776373307729252905810492299390625) (7384916771596047196833775977953637348519208799647388782319743774369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7384916771596047196833775977953637348519208799647388782319743774369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7384916771596047196833775977953637348519208799647388782319743774369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88059331107871009840405776373307729252905810492299390625 : Int) * 7384916771596047196833775977953637348519208799647388782319743774369 = (88059331107871009840405776373307729252905810492299390625 : Int) * 7384916771596047196833775977953637348519208799647388782319743774369 := rfl
  have hBridge19 : (q11EdgeS000G035082P01LogP2 * (q11EdgeS000G035082P01LogY ^ 2)) = q11EdgeS000G035082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 2 q11EdgeS000G035082P01LogP2 q11EdgeS000G035082P01LogP3 q11EdgeS000G035082P01LogP2_exact hBridge19
theorem q11EdgeS000G035082P01LogP4_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P01LogP4 := by
  have hBridge1 : q11EdgeS000G035082P01LogP4 = N3.frac (391772405347477636193277858022876816382979200694734211074541017154562890625) (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041) := rfl
  have hBridge2 : q11EdgeS000G035082P01LogP3 = N3.frac (88059331107871009840405776373307729252905810492299390625) (7384916771596047196833775977953637348519208799647388782319743774369) := rfl
  have hBridge3 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt4 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge8 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge10 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge9.trans hBridge8
  have hInt11 : (7384916771596047196833775977953637348519208799647388782319743774369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88059331107871009840405776373307729252905810492299390625 : Int) * (4448959586889933025 : Int) * (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 : Int) = (391772405347477636193277858022876816382979200694734211074541017154562890625 : Int) * 7384916771596047196833775977953637348519208799647388782319743774369 * 19473702681716782833889 := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogP3 * (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (391772405347477636193277858022876816382979200694734211074541017154562890625) (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391772405347477636193277858022876816382979200694734211074541017154562890625 : Int) * 143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 = (391772405347477636193277858022876816382979200694734211074541017154562890625 : Int) * 143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 := rfl
  have hBridge19 : (q11EdgeS000G035082P01LogP3 * (q11EdgeS000G035082P01LogY ^ 2)) = q11EdgeS000G035082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 3 q11EdgeS000G035082P01LogP3 q11EdgeS000G035082P01LogP4 q11EdgeS000G035082P01LogP3_exact hBridge19
theorem q11EdgeS000G035082P01LogP5_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P01LogP5 := by
  have hBridge1 : q11EdgeS000G035082P01LogP5 = N3.frac (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625) (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449) := rfl
  have hBridge2 : q11EdgeS000G035082P01LogP4 = N3.frac (391772405347477636193277858022876816382979200694734211074541017154562890625) (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041) := rfl
  have hBridge3 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt4 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge8 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge10 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge9.trans hBridge8
  have hInt11 : (143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391772405347477636193277858022876816382979200694734211074541017154562890625 : Int) * (4448959586889933025 : Int) * (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 : Int) = (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625 : Int) * 143811673539285190517563457624526253061110428347419137226072681093492749265197576822791041 * 19473702681716782833889 := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogP4 * (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625) (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625 : Int) * 2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 = (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625 : Int) * 2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 := rfl
  have hBridge19 : (q11EdgeS000G035082P01LogP4 * (q11EdgeS000G035082P01LogY ^ 2)) = q11EdgeS000G035082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 4 q11EdgeS000G035082P01LogP4 q11EdgeS000G035082P01LogP5 q11EdgeS000G035082P01LogP4_exact hBridge19
theorem q11EdgeS000G035082P01LogP6_exact : (q11EdgeS000G035082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P01LogP6 := by
  have hBridge1 : q11EdgeS000G035082P01LogP6 = N3.frac (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625) (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161) := rfl
  have hBridge2 : q11EdgeS000G035082P01LogP5 = N3.frac (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625) (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449) := rfl
  have hBridge3 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hInt4 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge8 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge10 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge9.trans hBridge8
  have hInt11 : (2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1742979598649589492265111024109758068400036446575529866668573536852537803768900327056650390625 : Int) * (4448959586889933025 : Int) * (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 : Int) = (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625 : Int) * 2800545772664156512311279835760915191374527897126415945958112241131383513831816715944071398541016868130460388449 * 19473702681716782833889 := rfl
  have hBridge15 : (q11EdgeS000G035082P01LogP5 * (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625) (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625 : Int) * 54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 = (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625 : Int) * 54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 := rfl
  have hBridge19 : (q11EdgeS000G035082P01LogP5 * (q11EdgeS000G035082P01LogY ^ 2)) = q11EdgeS000G035082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01LogY ^ 2) 5 q11EdgeS000G035082P01LogP5 q11EdgeS000G035082P01LogP6 q11EdgeS000G035082P01LogP5_exact hBridge19
def q11EdgeS000G035082P01LogPositive : QI := ⟨((1557487293569 : Rat) / 1099511627776), ((1557487293571 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P01LogPositive_exact : logPos q11EdgeS000G035082P01LogArgument q11EdgeS000G035082P01LogK = q11EdgeS000G035082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P01LogArgument q11EdgeS000G035082P01LogK q11EdgeS000G035082P01LogDown q11EdgeS000G035082P01LogUp q11EdgeS000G035082P01LogY q11EdgeS000G035082P01LogH0 q11EdgeS000G035082P01LogP6 q11EdgeS000G035082P01LogPositive
    q11EdgeS000G035082P01LogDown_exact q11EdgeS000G035082P01LogUp_exact q11EdgeS000G035082P01LogY_exact q11EdgeS000G035082P01LogH0_exact q11EdgeS000G035082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01LogDown = N3.frac (70828732431) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G035082P01LogUp = N3.frac (1133259718897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P01LogY = N3.frac (2109255695) (139548209167) := rfl
  have hBridge7 : q11EdgeS000G035082P01LogH0 = N3.frac (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932) (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157) := rfl
  have hBridge8 : q11EdgeS000G035082P01LogP6 = N3.frac (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625) (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70828732431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70828732430 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139548209167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139548209166 rfl
  have hInt15 : (0 : Int) * 139548209167 ≤ (2109255695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2109255695 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G035082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2109255695 : Int) * (1940926037365703265140670329460668145810714098909616179368989709005521563171207508779017803347703476274449662183932 : Int) * (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) = (4093909297887392409678053868532440565056339105141901216598183050116289143564171697918905798217533622503180332952284708492740 : Int) * 139548209167 * 1940778220456260463031716926182314227622547832708606250548971783104048775085448984149241479188924689614409049195157 := rfl
  have hBridge21 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0) = N3.frac (4093909297887392409678053868532440565056339105141901216598183050116289143564171697918905798217533622503180332952284708492740) (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4093909297887392409678053868532440565056339105141901216598183050116289143564171697918905798217533622503180332952284708492740 : Int) * (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) = (8187818595774784819356107737064881130112678210283802433196366100232578287128343395837811596435067245006360665904569416985480 : Int) * 1 * 270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) = N3.frac (8187818595774784819356107737064881130112678210283802433196366100232578287128343395837811596435067245006360665904569416985480) (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7610540086548889217463802071084574289336460596688615438590306267627946054274194144913315173523914576238488152696931761532414422556318847878791887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2109255695 : Int) * (7754445795165658933317253635927089630196030761570981818355664306948232650591163985372133789402752509746337890625 : Int) * (7610540086548889217463802071084574289336460596688615438590306267627946054274194144913315173523914576238488152696931761532414422556318847878791887 : Int) = (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * 139548209167 * 54536995723400584321765852898546887515260983260917603277997401745244755974032743747000342854811252500453151535045895538363733981348161 := rfl
  have hBridge31 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) = N3.frac (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375) (7610540086548889217463802071084574289336460596688615438590306267627946054274194144913315173523914576238488152696931761532414422556318847878791887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139548209167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2109255695 : Int) * (2109255695 : Int) * (19473702681716782833889 : Int) = (4448959586889933025 : Int) * 139548209167 * 139548209167 := rfl
  have hBridge36 : (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) = N3.frac (4448959586889933025) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G035082P01LogY ^ 2) = (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogY) := pow_two q11EdgeS000G035082P01LogY
  have hBridge38 : (q11EdgeS000G035082P01LogY ^ 2) = N3.frac (4448959586889933025) (19473702681716782833889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19473702681716782833889 - (4448959586889933025 : Int) * 1) * (19473702681716782833889 : Int) = (19469253722129892900864 : Int) * 1 * 19473702681716782833889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2)) = N3.frac (19469253722129892900864) (19473702681716782833889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7610540086548889217463802071084574289336460596688615438590306267627946054274194144913315173523914576238488152696931761532414422556318847878791887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19473702681716782833889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7608801383548598938520369820646738093987120439272898053336491573431824311142887754700221938127432729118451604162214153414463699185275138643853312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19469253722129892900864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * 19473702681716782833889 * (7608801383548598938520369820646738093987120439272898053336491573431824311142887754700221938127432729118451604162214153414463699185275138643853312 : Int) = (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * 7610540086548889217463802071084574289336460596688615438590306267627946054274194144913315173523914576238488152696931761532414422556318847878791887 * (19469253722129892900864 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))) = N3.frac (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375) (7608801383548598938520369820646738093987120439272898053336491573431824311142887754700221938127432729118451604162214153414463699185275138643853312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7608801383548598938520369820646738093987120439272898053336491573431824311142887754700221938127432729118451604162214153414463699185275138643853312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * (3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 : Int) = (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * 1 * 7608801383548598938520369820646738093987120439272898053336491573431824311142887754700221938127432729118451604162214153414463699185275138643853312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2)))) = N3.frac (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375) (3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G035082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G035082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G035082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G035082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133259718897 : Int) * 68719476736 - (70828732431 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS000G035082P01LogUp - q11EdgeS000G035082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133259718896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70828732431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1133259718896 : Int) = (1 : Int) * 1099511627776 * (70828732431 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G035082P01LogUp - q11EdgeS000G035082P01LogDown) / q11EdgeS000G035082P01LogDown) = N3.frac (1) (1133259718896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32548761474069006570337137566099935179833792990222952783717213953013915108777908728439838290878462230117820751138360545161872490959232537532039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8187818595774784819356107737064881130112678210283802433196366100232578287128343395837811596435067245006360665904569416985480 : Int) * 3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 - (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * 270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219) * (32548761474069006570337137566099935179833792990222952783717213953013915108777908728439838290878462230117820751138360545161872490959232537532039168 : Int) = (984016775752546804488448879321502030238940679179369396281200386962367015413544154612371903755021734464403750166288495420711201071153116460625685 : Int) * 270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 * 3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) = N3.frac (984016775752546804488448879321502030238940679179369396281200386962367015413544154612371903755021734464403750166288495420711201071153116460625685) (32548761474069006570337137566099935179833792990222952783717213953013915108777908728439838290878462230117820751138360545161872490959232537532039168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G035082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32548761474069006570337137566099935179833792990222952783717213953013915108777908728439838290878462230117820751138360545161872490959232537532039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15520458924326422963303154738473861303250214095221973792894942261225659899128870357723158975066405406054411292618923447209297414283386486784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((984016775752546804488448879321502030238940679179369396281200386962367015413544154612371903755021734464403750166288495420711201071153116460625685 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 32548761474069006570337137566099935179833792990222952783717213953013915108777908728439838290878462230117820751138360545161872490959232537532039168) * (15520458924326422963303154738473861303250214095221973792894942261225659899128870357723158975066405406054411292618923447209297414283386486784000000000000000000000 : Int) = (21985140451760649439442235850250453139934520066911858316412404932750080215897692827236998537575118030767693880715037962221606074907601910482557248887994744755481 : Int) * 32548761474069006570337137566099935179833792990222952783717213953013915108777908728439838290878462230117820751138360545161872490959232537532039168 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogK : Rat) * L2.lo)) = N3.frac (21985140451760649439442235850250453139934520066911858316412404932750080215897692827236998537575118030767693880715037962221606074907601910482557248887994744755481) (15520458924326422963303154738473861303250214095221973792894942261225659899128870357723158975066405406054411292618923447209297414283386486784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (292938853266621059133034238094899416618504136912006575053454925577125235979001178555958544617906160071060386760245244906456852418633092837788352512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8187818595774784819356107737064881130112678210283802433196366100232578287128343395837811596435067245006360665904569416985480 : Int) * 3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 + (16356108955021969573527042473338670407266421850238780547108140474938787788444357752825069889599686379858006201195068359375 : Int) * 270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219) * (292938853266621059133034238094899416618504136912006575053454925577125235979001178555958544617906160071060386760245244906456852418633092837788352512 : Int) = (8856150981772921240398558754672591655464789277155218721773522511626239910926152045144487707114616041273568812259594810488898942595362088672974915 : Int) * 270832125054988273269782304570023884612391354084283109212651522965384754990194373138166017482248540096122106574183362039404219 * 3804400691774299469260184910323369046993560219636449026668245786715912155571443877350110969063716364559225802081107076707231849592637569321926656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) = N3.frac (8856150981772921240398558754672591655464789277155218721773522511626239910926152045144487707114616041273568812259594810488898942595362088672974915) (292938853266621059133034238094899416618504136912006575053454925577125235979001178555958544617906160071060386760245244906456852418633092837788352512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (292938853266621059133034238094899416618504136912006575053454925577125235979001178555958544617906160071060386760245244906456852418633092837788352512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133259718896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (97646284422207019711011412698299805539501378970668858351151641859041745326333726185319514872635386690353462253415081635485617472877697612596117504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8856150981772921240398558754672591655464789277155218721773522511626239910926152045144487707114616041273568812259594810488898942595362088672974915 : Int) * 1133259718896 + (1 : Int) * 292938853266621059133034238094899416618504136912006575053454925577125235979001178555958544617906160071060386760245244906456852418633092837788352512) * (97646284422207019711011412698299805539501378970668858351151641859041745326333726185319514872635386690353462253415081635485617472877697612596117504 : Int) = (2952050327343804496415620091213621365389578938781302425935259502517897348129526271547411282616845638535991214475908577137688102188570250589467329 : Int) * 292938853266621059133034238094899416618504136912006575053454925577125235979001178555958544617906160071060386760245244906456852418633092837788352512 * 1133259718896 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogUp - q11EdgeS000G035082P01LogDown) / q11EdgeS000G035082P01LogDown)) = N3.frac (2952050327343804496415620091213621365389578938781302425935259502517897348129526271547411282616845638535991214475908577137688102188570250589467329) (97646284422207019711011412698299805539501378970668858351151641859041745326333726185319514872635386690353462253415081635485617472877697612596117504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G035082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (97646284422207019711011412698299805539501378970668858351151641859041745326333726185319514872635386690353462253415081635485617472877697612596117504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (46561376772979268889909464215421583909750642285665921378684826783676979697386611073169476925199216218163233877856770341627892242850159460352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2952050327343804496415620091213621365389578938781302425935259502517897348129526271547411282616845638535991214475908577137688102188570250589467329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 97646284422207019711011412698299805539501378970668858351151641859041745326333726185319514872635386690353462253415081635485617472877697612596117504) * (46561376772979268889909464215421583909750642285665921378684826783676979697386611073169476925199216218163233877856770341627892242850159460352000000000000000000000 : Int) = (65955421355323034554873017032416746246363952450148013269478504461361037584963813789131906954394650303313737519126045103980616709278022074601893047240077619593397 : Int) * 97646284422207019711011412698299805539501378970668858351151641859041745326333726185319514872635386690353462253415081635485617472877697612596117504 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogUp - q11EdgeS000G035082P01LogDown) / q11EdgeS000G035082P01LogDown)) + ((q11EdgeS000G035082P01LogK : Rat) * L2.hi)) = N3.frac (65955421355323034554873017032416746246363952450148013269478504461361037584963813789131906954394650303313737519126045103980616709278022074601893047240077619593397) (46561376772979268889909464215421583909750642285665921378684826783676979697386611073169476925199216218163233877856770341627892242850159460352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15520458924326422963303154738473861303250214095221973792894942261225659899128870357723158975066405406054411292618923447209297414283386486784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557487293569 : Int) * 15520458924326422963303154738473861303250214095221973792894942261225659899128870357723158975066405406054411292618923447209297414283386486784000000000000000000000 ≤ (21985140451760649439442235850250453139934520066911858316412404932750080215897692827236998537575118030767693880715037962221606074907601910482557248887994744755481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1342192874231199128506870522759334436505758001496860142018465305967919355680061552441817955679218804027778775507612992486182490044611687851467710632553407840256 rfl
  have hInt114 : (21985140451760649439442235850250453139934520066911858316412404932750080215897692827236998537575118030767693880715037962221606074907601910482557248887994744755481 : Int) * 1099511627776 < ((1557487293569 : Int)+1) * 15520458924326422963303154738473861303250214095221973792894942261225659899128870357723158975066405406054411292618923447209297414283386486784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14178266050095223834796284215714526866744456093725113650876476955257740543448808805281341019387186602026632517111310454723114924238774798932532289367446592159743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogK : Rat) * L2.lo))) = N3.frac (1557487293569) 1099511627776 := root129_rdn_cert (1557487293569 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (46561376772979268889909464215421583909750642285665921378684826783676979697386611073169476925199216218163233877856770341627892242850159460352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557487293571 : Int)-1) * 46561376772979268889909464215421583909750642285665921378684826783676979697386611073169476925199216218163233877856770341627892242850159460352000000000000000000000 < (65955421355323034554873017032416746246363952450148013269478504461361037584963813789131906954394650303313737519126045103980616709278022074601893047240077619593397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2639996673936847086983444380980292720290868788524225619845569473368319040455575244343950990473857574604593711852857830330572040619732005354607783723246731395071 rfl
  have hInt118 : (65955421355323034554873017032416746246363952450148013269478504461361037584963813789131906954394650303313737519126045103980616709278022074601893047240077619593397 : Int) * 1099511627776 ≤ (1557487293571 : Int) * 46561376772979268889909464215421583909750642285665921378684826783676979697386611073169476925199216218163233877856770341627892242850159460352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43921380099042421802926019834441291189459773497141695758839257310308660656931035828825525934725358643558640166003912511297320202230427454997392216276753268604928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogUp - q11EdgeS000G035082P01LogDown) / q11EdgeS000G035082P01LogDown)) + ((q11EdgeS000G035082P01LogK : Rat) * L2.hi))) = N3.frac (1557487293571) 1099511627776 := root129_rup_cert (1557487293571 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G035082P01LogPositive.lo = N3.frac (1557487293569) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G035082P01LogPositive.hi = N3.frac (1557487293571) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557487293569 : Int) * 1099511627776 = (1557487293569 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogK : Rat) * L2.lo))) = q11EdgeS000G035082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557487293571 : Int) * 1099511627776 = (1557487293571 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P01LogY * q11EdgeS000G035082P01LogP6) / ((1 : Rat) - (q11EdgeS000G035082P01LogY ^ 2))))) + ((q11EdgeS000G035082P01LogUp - q11EdgeS000G035082P01LogDown) / q11EdgeS000G035082P01LogDown)) + ((q11EdgeS000G035082P01LogK : Rat) * L2.hi))) = q11EdgeS000G035082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G035082P01LogValue : QI := ⟨((1557487293569 : Rat) / 1099511627776), ((1557487293571 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P01LogValue_exact : logI q11EdgeS000G035082P01LogArgument = q11EdgeS000G035082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P01LogArgument q11EdgeS000G035082P01LogK q11EdgeS000G035082P01LogPositive q11EdgeS000G035082P01LogValue q11EdgeS000G035082P01LogK_exact q11EdgeS000G035082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01LogArgument = N3.frac (2580558222644639090930252013180663464129) (625927517902321521513698960004006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625927517902321521513698960004006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625927517902321521513698960004006249999 rfl
  have hInt7 : (0 : Int) * 625927517902321521513698960004006250000 < (2580558222644639090930252013180663464129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2580558222644639090930252013180663464128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P01LogPositive.lo = N3.frac (1557487293569) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082P01LogPositive.hi = N3.frac (1557487293571) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082P01LogValue.lo = N3.frac (1557487293569) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082P01LogValue.hi = N3.frac (1557487293571) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557487293569 : Int) * 1099511627776 = (1557487293569 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082P01LogPositive.lo = q11EdgeS000G035082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557487293571 : Int) * 1099511627776 = (1557487293571 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082P01LogPositive.hi = q11EdgeS000G035082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P01AtanMagnitude : Rat := ((50775260963866612127 : Rat) / 1559197452500000000)
def q11EdgeS000G035082P01AtanReduced : Rat := ((1559197452500000000 : Rat) / 50775260963866612127)
def q11EdgeS000G035082P01AtanRatio : Rat := ((1559197452500000000 : Rat) / 50775260963866612127)
def q11EdgeS000G035082P01AtanDown : Rat := ((33763602519 : Rat) / 1099511627776)
def q11EdgeS000G035082P01AtanUp : Rat := ((4220450315 : Rat) / 137438953472)
def q11EdgeS000G035082P01AtanIndex : Nat := 0
theorem q11EdgeS000G035082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P01AtanArgument = q11EdgeS000G035082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P01AtanArgument = N3.frac (50775260963866612127) (1559197452500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt5 : (0 : Int) * 1559197452500000000 ≤ (50775260963866612127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50775260963866612127 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P01AtanMagnitude = N3.frac (50775260963866612127) (1559197452500000000) := rfl
  have hInt8 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50775260963866612127 : Int) * 1559197452500000000 = (50775260963866612127 : Int) * 1559197452500000000 := rfl
  have hBridge11 : q11EdgeS000G035082P01AtanArgument = q11EdgeS000G035082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P01AtanMagnitude = q11EdgeS000G035082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P01AtanMagnitude = N3.frac (50775260963866612127) (1559197452500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt5 : (1 : Int) * 1559197452500000000 < (50775260963866612127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49216063511366612126 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1559197452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1559197452500000000 * (50775260963866612127 : Int) = (1559197452500000000 : Int) * 1 * (50775260963866612127 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P01AtanMagnitude) = N3.frac (1559197452500000000) (50775260963866612127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P01AtanReduced = N3.frac (1559197452500000000) (50775260963866612127) := rfl
  have hInt14 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1559197452500000000 : Int) * 50775260963866612127 = (1559197452500000000 : Int) * 50775260963866612127 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P01AtanMagnitude) = q11EdgeS000G035082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P01AtanIndex_exact : atIdx q11EdgeS000G035082P01AtanReduced = q11EdgeS000G035082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P01AtanReduced = N3.frac (1559197452500000000) (50775260963866612127) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50775260963866612127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50775260963866612126 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1559197452500000000 : Int) * 8 < (1 : Int) * 50775260963866612127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38301681343866612126 rfl
  have hBridge13 : q11EdgeS000G035082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P01AtanIndex]
theorem q11EdgeS000G035082P01AtanRatio_exact : (q11EdgeS000G035082P01AtanReduced - (q11EdgeS000G035082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P01AtanReduced * ((q11EdgeS000G035082P01AtanIndex : Rat) / 4)) = q11EdgeS000G035082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P01AtanReduced = N3.frac (1559197452500000000) (50775260963866612127) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1559197452500000000 : Int) * 1 - (0 : Int) * 50775260963866612127) * (50775260963866612127 : Int) = (1559197452500000000 : Int) * 50775260963866612127 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P01AtanReduced - ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1559197452500000000) (50775260963866612127) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1559197452500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50775260963866612127 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P01AtanReduced * ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P01AtanReduced * ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1559197452500000000 : Int) * 1 * (50775260963866612127 : Int) = (1559197452500000000 : Int) * 50775260963866612127 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P01AtanReduced - ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P01AtanReduced * ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1559197452500000000) (50775260963866612127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P01AtanRatio = N3.frac (1559197452500000000) (50775260963866612127) := rfl
  have hInt35 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50775260963866612127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1559197452500000000 : Int) * 50775260963866612127 = (1559197452500000000 : Int) * 50775260963866612127 := rfl
  have hBridge38 : ((q11EdgeS000G035082P01AtanReduced - ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P01AtanReduced * ((q11EdgeS000G035082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P01AtanDown_exact : rdn q11EdgeS000G035082P01AtanRatio = q11EdgeS000G035082P01AtanDown := by
  have hBridge1 : q11EdgeS000G035082P01AtanRatio = N3.frac (1559197452500000000) (50775260963866612127) := rfl
  have hInt2 : 0 < (50775260963866612127 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33763602519 : Int) * 50775260963866612127 ≤ (1559197452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39978327448826852087 rfl
  have hInt4 : (1559197452500000000 : Int) * 1099511627776 < ((33763602519 : Int)+1) * 50775260963866612127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10796933515039760039 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P01AtanRatio) = N3.frac (33763602519) 1099511627776 := root129_rdn_cert (33763602519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33763602519 : Int) * 1099511627776 = (33763602519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P01AtanRatio) = q11EdgeS000G035082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P01AtanUp_exact : rup q11EdgeS000G035082P01AtanRatio = q11EdgeS000G035082P01AtanUp := by
  have hBridge1 : q11EdgeS000G035082P01AtanRatio = N3.frac (1559197452500000000) (50775260963866612127) := rfl
  have hInt2 : 0 < (50775260963866612127 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33763602520 : Int)-1) * 50775260963866612127 < (1559197452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39978327448826852086 rfl
  have hInt4 : (1559197452500000000 : Int) * 1099511627776 ≤ (33763602520 : Int) * 50775260963866612127 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10796933515039760040 rfl
  have hBridge5 : (rup q11EdgeS000G035082P01AtanRatio) = N3.frac (33763602520) 1099511627776 := root129_rup_cert (33763602520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P01AtanUp = N3.frac (4220450315) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33763602520 : Int) * 137438953472 = (4220450315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P01AtanRatio) = q11EdgeS000G035082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P01AtanH0 : Rat := ((993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G035082P01AtanH1 : Rat := ((821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G035082P01AtanH2 : Rat := ((135955656529107943611468610476732925358176177791263923431759498655885276877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G035082P01AtanH3 : Rat := ((16064736249057123466996362276488431734899691091175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G035082P01AtanH4 : Rat := ((13287924188065371713459687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P01AtanP1 : Rat := ((1139980855061023145361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P01AtanP2 : Rat := ((1299556349905661459850567951579749735820321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P01AtanP3 : Rat := ((1481469358965438136386102383578798377974132737667419796960680881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P01AtanP4 : Rat := ((1688846706580126002207051025321438603768922598986422448531751230448273990402796543041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P01AtanP5 : Rat := ((1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P01AtanP6 : Rat := ((2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P01AtanH6_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 6 0 = q11EdgeS000G035082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P01AtanH5_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 5 1 = q11EdgeS000G035082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1139980855061023145361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH6)) = q11EdgeS000G035082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P01AtanDown ^ 2) 5 0 q11EdgeS000G035082P01AtanH6 q11EdgeS000G035082P01AtanH5 q11EdgeS000G035082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e27e266648c93e6 : q11EdgeS000G035082P01AtanH4 = N3.frac (13287924188065371713459687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanH4_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 4 2 = q11EdgeS000G035082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH4 = N3.frac (13287924188065371713459687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e27e266648c93e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1139980855061023145361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1139980855061023145361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH5) = N3.frac (-1139980855061023145361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1139980855061023145361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287924188065371713459687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH5)) = N3.frac (13287924188065371713459687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287924188065371713459687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287924188065371713459687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH5)) = q11EdgeS000G035082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P01AtanDown ^ 2) 4 1 q11EdgeS000G035082P01AtanH5 q11EdgeS000G035082P01AtanH4 q11EdgeS000G035082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_48cf76ed759aa2d9 : q11EdgeS000G035082P01AtanH3 = N3.frac (16064736249057123466996362276488431734899691091175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanH3_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 3 3 = q11EdgeS000G035082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH3 = N3.frac (16064736249057123466996362276488431734899691091175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48cf76ed759aa2d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P01AtanH4 = N3.frac (13287924188065371713459687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e27e266648c93e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1139980855061023145361 : Int) * (13287924188065371713459687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1683108797544090463452983341525925902223840223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH4) = N3.frac (-1683108797544090463452983341525925902223840223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1683108797544090463452983341525925902223840223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064736249057123466996362276488431734899691091175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH4)) = N3.frac (16064736249057123466996362276488431734899691091175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064736249057123466996362276488431734899691091175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064736249057123466996362276488431734899691091175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH4)) = q11EdgeS000G035082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P01AtanDown ^ 2) 3 2 q11EdgeS000G035082P01AtanH4 q11EdgeS000G035082P01AtanH3 q11EdgeS000G035082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7970fce2ea39659e : q11EdgeS000G035082P01AtanH2 = N3.frac (135955656529107943611468610476732925358176177791263923431759498655885276877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanH2_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 2 4 = q11EdgeS000G035082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH2 = N3.frac (135955656529107943611468610476732925358176177791263923431759498655885276877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7970fce2ea39659e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P01AtanH3 = N3.frac (16064736249057123466996362276488431734899691091175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48cf76ed759aa2d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1139980855061023145361 : Int) * (16064736249057123466996362276488431734899691091175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18313491765529953289059416094360072108016453631747268720835768729289175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH3) = N3.frac (-18313491765529953289059416094360072108016453631747268720835768729289175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18313491765529953289059416094360072108016453631747268720835768729289175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135955656529107943611468610476732925358176177791263923431759498655885276877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH3)) = N3.frac (135955656529107943611468610476732925358176177791263923431759498655885276877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135955656529107943611468610476732925358176177791263923431759498655885276877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135955656529107943611468610476732925358176177791263923431759498655885276877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH3)) = q11EdgeS000G035082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P01AtanDown ^ 2) 2 3 q11EdgeS000G035082P01AtanH3 q11EdgeS000G035082P01AtanH2 q11EdgeS000G035082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_503a8ff25dbb5bc3 : q11EdgeS000G035082P01AtanH1 = N3.frac (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanH1_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 1 5 = q11EdgeS000G035082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH1 = N3.frac (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_503a8ff25dbb5bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P01AtanH2 = N3.frac (135955656529107943611468610476732925358176177791263923431759498655885276877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7970fce2ea39659e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1139980855061023145361 : Int) * (135955656529107943611468610476732925358176177791263923431759498655885276877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-154986845580435247736519717147590398180275221211623806851595405747598882566624761204004903117597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH2) = N3.frac (-154986845580435247736519717147590398180275221211623806851595405747598882566624761204004903117597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-154986845580435247736519717147590398180275221211623806851595405747598882566624761204004903117597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH2)) = N3.frac (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH2)) = q11EdgeS000G035082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P01AtanDown ^ 2) 1 4 q11EdgeS000G035082P01AtanH2 q11EdgeS000G035082P01AtanH1 q11EdgeS000G035082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_887a0366cbed7206 : q11EdgeS000G035082P01AtanH0 = N3.frac (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanH0_exact : hsum (-q11EdgeS000G035082P01AtanDown ^ 2) 0 6 = q11EdgeS000G035082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge8 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (-1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P01AtanH0 = N3.frac (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_887a0366cbed7206
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P01AtanH1 = N3.frac (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_503a8ff25dbb5bc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1139980855061023145361 : Int) * (821890048292809075978873797723834792927500415443676445009056232794311797777846737475228388761228969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-312312973339660698891295970666931050081271852704500556903597254671992654607535722631908726062276219678479596365430387603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH1) = N3.frac (-312312973339660698891295970666931050081271852704500556903597254671992654607535722631908726062276219678479596365430387603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-312312973339660698891295970666931050081271852704500556903597254671992654607535722631908726062276219678479596365430387603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH1)) = N3.frac (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P01AtanDown ^ 2)) * q11EdgeS000G035082P01AtanH1)) = q11EdgeS000G035082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P01AtanDown ^ 2) 0 5 q11EdgeS000G035082P01AtanH1 q11EdgeS000G035082P01AtanH0 q11EdgeS000G035082P01AtanH1_exact hBridge33
theorem q11EdgeS000G035082P01AtanP0_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2511dedb4fdfb5d : q11EdgeS000G035082P01AtanP1 = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanP1_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP1 = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2511dedb4fdfb5d
  have hBridge2 : q11EdgeS000G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge10 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1139980855061023145361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01AtanP0 * (q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1139980855061023145361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1139980855061023145361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P01AtanP0 * (q11EdgeS000G035082P01AtanDown ^ 2)) = q11EdgeS000G035082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01AtanDown ^ 2) 0 q11EdgeS000G035082P01AtanP0 q11EdgeS000G035082P01AtanP1 q11EdgeS000G035082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb54ea3460d00246 : q11EdgeS000G035082P01AtanP2 = N3.frac (1299556349905661459850567951579749735820321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanP2_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP2 = N3.frac (1299556349905661459850567951579749735820321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb54ea3460d00246
  have hBridge2 : q11EdgeS000G035082P01AtanP1 = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2511dedb4fdfb5d
  have hBridge3 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge10 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1139980855061023145361 : Int) * (1139980855061023145361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1299556349905661459850567951579749735820321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01AtanP1 * (q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (1299556349905661459850567951579749735820321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1299556349905661459850567951579749735820321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1299556349905661459850567951579749735820321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P01AtanP1 * (q11EdgeS000G035082P01AtanDown ^ 2)) = q11EdgeS000G035082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01AtanDown ^ 2) 1 q11EdgeS000G035082P01AtanP1 q11EdgeS000G035082P01AtanP2 q11EdgeS000G035082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e416f421a486734 : q11EdgeS000G035082P01AtanP3 = N3.frac (1481469358965438136386102383578798377974132737667419796960680881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanP3_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP3 = N3.frac (1481469358965438136386102383578798377974132737667419796960680881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e416f421a486734
  have hBridge2 : q11EdgeS000G035082P01AtanP2 = N3.frac (1299556349905661459850567951579749735820321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb54ea3460d00246
  have hBridge3 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge10 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1299556349905661459850567951579749735820321 : Int) * (1139980855061023145361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1481469358965438136386102383578798377974132737667419796960680881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01AtanP2 * (q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (1481469358965438136386102383578798377974132737667419796960680881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1481469358965438136386102383578798377974132737667419796960680881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1481469358965438136386102383578798377974132737667419796960680881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P01AtanP2 * (q11EdgeS000G035082P01AtanDown ^ 2)) = q11EdgeS000G035082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01AtanDown ^ 2) 2 q11EdgeS000G035082P01AtanP2 q11EdgeS000G035082P01AtanP3 q11EdgeS000G035082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9660b9d1da4bb513 : q11EdgeS000G035082P01AtanP4 = N3.frac (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanP4_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP4 = N3.frac (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9660b9d1da4bb513
  have hBridge2 : q11EdgeS000G035082P01AtanP3 = N3.frac (1481469358965438136386102383578798377974132737667419796960680881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e416f421a486734
  have hBridge3 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge10 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1481469358965438136386102383578798377974132737667419796960680881 : Int) * (1139980855061023145361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01AtanP3 * (q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P01AtanP3 * (q11EdgeS000G035082P01AtanDown ^ 2)) = q11EdgeS000G035082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01AtanDown ^ 2) 3 q11EdgeS000G035082P01AtanP3 q11EdgeS000G035082P01AtanP4 q11EdgeS000G035082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f10a768670e807da : q11EdgeS000G035082P01AtanP5 = N3.frac (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanP5_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP5 = N3.frac (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f10a768670e807da
  have hBridge2 : q11EdgeS000G035082P01AtanP4 = N3.frac (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9660b9d1da4bb513
  have hBridge3 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge10 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1688846706580126002207051025321438603768922598986422448531751230448273990402796543041 : Int) * (1139980855061023145361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01AtanP4 * (q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P01AtanP4 * (q11EdgeS000G035082P01AtanDown ^ 2)) = q11EdgeS000G035082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01AtanDown ^ 2) 4 q11EdgeS000G035082P01AtanP4 q11EdgeS000G035082P01AtanP5 q11EdgeS000G035082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4dd9c5b1df43b75c : q11EdgeS000G035082P01AtanP6 = N3.frac (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanP6_exact : (q11EdgeS000G035082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P01AtanP6 = N3.frac (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4dd9c5b1df43b75c
  have hBridge2 : q11EdgeS000G035082P01AtanP5 = N3.frac (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f10a768670e807da
  have hBridge3 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33763602519 : Int) * (33763602519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1139980855061023145361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P01AtanDown ^ 2) = (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanDown) := pow_two q11EdgeS000G035082P01AtanDown
  have hBridge10 : (q11EdgeS000G035082P01AtanDown ^ 2) = N3.frac (1139980855061023145361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1925252912634204904071811059100936910891836846488791842480725630675832013213177430434828852441899235982801 : Int) * (1139980855061023145361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P01AtanP5 * (q11EdgeS000G035082P01AtanDown ^ 2)) = N3.frac (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P01AtanP5 * (q11EdgeS000G035082P01AtanDown ^ 2)) = q11EdgeS000G035082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P01AtanDown ^ 2) 5 q11EdgeS000G035082P01AtanP5 q11EdgeS000G035082P01AtanP6 q11EdgeS000G035082P01AtanP5_exact hBridge19
def q11EdgeS000G035082P01AtanSeries : QI := ⟨((527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Rat) / (5005 * 2 ^ 520)), ((527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082P01AtanShifted : QI := ⟨((527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Rat) / (5005 * 2 ^ 520)), ((527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082P01AtanPositive : QI := ⟨((504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G035082P01AtanValue : QI := ⟨((1693355830347 : Rat) / 1099511627776), ((1693355830349 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc85caab0e524910 : q11EdgeS000G035082P01AtanSeries.lo = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f593ac72c07d75b5 : q11EdgeS000G035082P01AtanSeries.hi = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanSeries_exact : atser q11EdgeS000G035082P01AtanRatio = q11EdgeS000G035082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P01AtanRatio q11EdgeS000G035082P01AtanDown q11EdgeS000G035082P01AtanUp q11EdgeS000G035082P01AtanH0 q11EdgeS000G035082P01AtanP6 q11EdgeS000G035082P01AtanSeries
    q11EdgeS000G035082P01AtanDown_exact q11EdgeS000G035082P01AtanUp_exact q11EdgeS000G035082P01AtanH0_exact q11EdgeS000G035082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01AtanDown = N3.frac (33763602519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P01AtanUp = N3.frac (4220450315) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G035082P01AtanH0 = N3.frac (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_887a0366cbed7206
  have hBridge7 : q11EdgeS000G035082P01AtanP6 = N3.frac (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4dd9c5b1df43b75c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33763602519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33763602519 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33763602519 : Int) * (993853890090120146318637585250492640566855458386546551882900255013477341821876324209781552286790788883144241613142354562157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (33556087706964729709256600550011610565034042542688902834864255243198785957286527509395841103230019689960926112769837826000435227273483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanH0) = N3.frac (33556087706964729709256600550011610565034042542688902834864255243198785957286527509395841103230019689960926112769837826000435227273483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33763602519 : Int) * (2194751461553466197133341871834174778021578815865439536539784312539221541260619002025724216003494155359239086159148307118936161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) = N3.frac (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) / (13 : Rat)) = N3.frac (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((33556087706964729709256600550011610565034042542688902834864255243198785957286527509395841103230019689960926112769837826000435227273483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanH0) - ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) / (13 : Rat))) = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((33556087706964729709256600550011610565034042542688902834864255243198785957286527509395841103230019689960926112769837826000435227273483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (74102715975885542946712652202748518685495644343711391500956854158565943716806098172295008242254875376688982159366277817135498598139789559 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (527368670844635338729023491356271415662893619013491593257435674375349465397058484719121580778694324872523612871158812615936923639060053317358392141109393683319 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanH0) + ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) / (13 : Rat))) = N3.frac (527368670844635338729023491356271415662893619013491593257435674375349465397058484719121580778694324872523612871158812615936923639060053317358392141109393683319) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4220450315 : Int) * 1099511627776 - (33763602519 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P01AtanUp - q11EdgeS000G035082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((527368670844635338729023491356271415662893619013491593257435674375349465397058484719121580778694324872523612871158812615936923639060053317358392141109393683319 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanH0) + ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P01AtanUp - q11EdgeS000G035082P01AtanDown)) = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P01AtanSeries.lo = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc85caab0e524910
  have hBridge52 : q11EdgeS000G035082P01AtanSeries.hi = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f593ac72c07d75b5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanH0) - ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) / (13 : Rat))) = q11EdgeS000G035082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanH0) + ((q11EdgeS000G035082P01AtanDown * q11EdgeS000G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P01AtanUp - q11EdgeS000G035082P01AtanDown)) = q11EdgeS000G035082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7cbcae45572e4f1 : q11EdgeS000G035082P01AtanShifted.lo = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7770990c0bdb602e : q11EdgeS000G035082P01AtanShifted.hi = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanShifted_exact : atanS q11EdgeS000G035082P01AtanReduced = q11EdgeS000G035082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P01AtanReduced q11EdgeS000G035082P01AtanRatio q11EdgeS000G035082P01AtanIndex q11EdgeS000G035082P01AtanSeries q11EdgeS000G035082P01AtanShifted
    q11EdgeS000G035082P01AtanIndex_exact q11EdgeS000G035082P01AtanRatio_exact q11EdgeS000G035082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01AtanSeries.lo = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc85caab0e524910
  have hBridge5 : q11EdgeS000G035082P01AtanSeries.hi = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f593ac72c07d75b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P01AtanSeries.lo) = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P01AtanSeries.hi) = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P01AtanShifted.lo = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7cbcae45572e4f1
  have hBridge17 : q11EdgeS000G035082P01AtanShifted.hi = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7770990c0bdb602e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P01AtanSeries.lo) = q11EdgeS000G035082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P01AtanSeries.hi) = q11EdgeS000G035082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7aecf59decf38343 : q11EdgeS000G035082P01AtanPositive.lo = N3.frac (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5eb566c94b8cfa14 : q11EdgeS000G035082P01AtanPositive.hi = N3.frac (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P01AtanPositive_exact : atanP q11EdgeS000G035082P01AtanMagnitude = q11EdgeS000G035082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P01AtanMagnitude q11EdgeS000G035082P01AtanReduced q11EdgeS000G035082P01AtanShifted q11EdgeS000G035082P01AtanPositive
    q11EdgeS000G035082P01AtanReduced_exact q11EdgeS000G035082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01AtanMagnitude = N3.frac (50775260963866612127) (1559197452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt7 : (1 : Int) * 1559197452500000000 < (50775260963866612127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49216063511366612126 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P01AtanShifted.lo = N3.frac (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7cbcae45572e4f1
  have hBridge24 : q11EdgeS000G035082P01AtanShifted.hi = N3.frac (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7770990c0bdb602e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (527368670860259690223355032474336309798008416373763326961473854985399545979983470271914507707396456918356390186813746406199563786651770435633230009067376014199 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P01AtanShifted.hi) = N3.frac (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (527368670844635338671964400054839547593924876817375233869604028230691693941321707017025804116753629279856456524622558575886407376348019398164058220541755722889 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P01AtanShifted.lo) = N3.frac (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P01AtanPositive.lo = N3.frac (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7aecf59decf38343
  have hBridge46 : q11EdgeS000G035082P01AtanPositive.hi = N3.frac (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eb566c94b8cfa14
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P01AtanShifted.hi) = q11EdgeS000G035082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P01AtanShifted.lo) = q11EdgeS000G035082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P01AtanValue_exact : atanI q11EdgeS000G035082P01AtanArgument = q11EdgeS000G035082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P01AtanArgument q11EdgeS000G035082P01AtanMagnitude q11EdgeS000G035082P01AtanPositive q11EdgeS000G035082P01AtanValue
    q11EdgeS000G035082P01AtanMagnitude_exact q11EdgeS000G035082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01AtanArgument = N3.frac (50775260963866612127) (1559197452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1559197452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559197452499999999 rfl
  have hInt7 : (0 : Int) * 1559197452500000000 ≤ (50775260963866612127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50775260963866612127 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P01AtanPositive.lo = N3.frac (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7aecf59decf38343
  have hBridge10 : q11EdgeS000G035082P01AtanPositive.hi = N3.frac (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eb566c94b8cfa14
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1693355830347 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58276156536773753525917626223734938070568439484647697042222798847177356480908181800276897171560396707543657971932354324203122552293389743599321696074889208901416527748661248 rfl
  have hInt13 : (504638418165587537715537092901986130048010706743984155190752088154394501870142461921713056209960519329621482177933426635715079888702338500161262889397674248110871700563531173 : Int) * 1099511627776 < ((1693355830347 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 269390243313630047662402662428707737066317429324263088385054667099245636539199741143538439070262609423260099109236408783819524827949738101038863915621648391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P01AtanPositive.lo) = N3.frac (1693355830347) 1099511627776 := root129_rdn_cert (1693355830347 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1693355830349 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58276159534754711270817907746813912888733729005173546965923565980132836069743571282563176882835410088053539500760889755655562536688337174081870131470852287319828135344603135 rfl
  have hInt17 : (504638418165885548572876692762022617937544599820020494487530836398637188351116849801808496362565690513983578223732064749680430545337425613992948159008500259711648993368107611 : Int) * 1099511627776 ≤ (1693355830349 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269390240315649089917502380905628762248152139803737238461353899966290156950364351661252159358987596042750217580407873352367084843554790670556315480225685312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G035082P01AtanPositive.hi) = N3.frac (1693355830349) 1099511627776 := root129_rup_cert (1693355830349 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P01AtanValue.lo = N3.frac (1693355830347) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G035082P01AtanValue.hi = N3.frac (1693355830349) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693355830347 : Int) * 1099511627776 = (1693355830347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P01AtanPositive.lo) = q11EdgeS000G035082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693355830349 : Int) * 1099511627776 = (1693355830349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P01AtanPositive.hi) = q11EdgeS000G035082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P01 : EV := ⟨⟨((-136366869811 : Rat) / 274877906944), ((-545467479241 : Rat) / 1099511627776)⟩, ⟨((1557487293569 : Rat) / 2199023255552), ((1557487293571 : Rat) / 2199023255552)⟩, ⟨((1693355830347 : Rat) / 1099511627776), ((1693355830349 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G035082P01AtU_exact : edge q11EdgeS000G035082P01U q11EdgeS000G035082Y = q11EdgeS000G035082P01 := by
  refine q11Edge082_exact q11EdgeS000G035082P01U q11EdgeS000G035082Y q11EdgeS000G035082P01LogArgument q11EdgeS000G035082P01AtanArgument q11EdgeS000G035082P01LogValue q11EdgeS000G035082P01AtanValue q11EdgeS000G035082P01
    q11EdgeS000G035082P01LogArgument_exact q11EdgeS000G035082P01AtanArgument_exact q11EdgeS000G035082P01LogValue_exact q11EdgeS000G035082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P01U = N3.frac (50775260963866612127) (25018543480832802500) := rfl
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
  have hInt18 : (0 : Int) * 25018543480832802500 ≤ (50775260963866612127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50775260963866612127 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P01LogValue.lo = N3.frac (1557487293569) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082P01LogValue.hi = N3.frac (1557487293571) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557487293569 : Int) * (2199023255552 : Int) = (1557487293569 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) = N3.frac (1557487293569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557487293571 : Int) * (2199023255552 : Int) = (1557487293571 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) = N3.frac (1557487293571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P01AtanValue.lo = N3.frac (1693355830347) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G035082P01AtanValue.hi = N3.frac (1693355830349) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557487293569 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641535961983 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641535961983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50775260963866612127 : Int) * (-641535961983 : Int) * (55016358934390215465741844480000 : Int) = (-32574155887392034814190078767841 : Int) * 25018543480832802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) - (1 : Rat))) = N3.frac (-32574155887392034814190078767841) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10113301274704083725320192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (1693355830347 : Int) * (10113301274704083725320192 : Int) = (970689741490097276109375 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.lo) = N3.frac (970689741490097276109375) (10113301274704083725320192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10113301274704083725320192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32574155887392034814190078767841 : Int) * 10113301274704083725320192 + (970689741490097276109375 : Int) * 55016358934390215465741844480000) * (55016358934390215465741844480000 : Int) = (-27293603693685905632155078767841 : Int) * 55016358934390215465741844480000 * 10113301274704083725320192 := rfl
  have hBridge57 : ((q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.lo)) = N3.frac (-27293603693685905632155078767841) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557487293571 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641535961981 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641535961981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25018543480832802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50775260963866612127 : Int) * (-641535961981 : Int) * (55016358934390215465741844480000 : Int) = (-32574155887290484292262345543587 : Int) * 25018543480832802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) - (1 : Rat))) = N3.frac (-32574155887290484292262345543587) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (1693355830349 : Int) * (171926121669969423330443264 : Int) = (16501725605351143662015625 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.hi) = N3.frac (16501725605351143662015625) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32574155887290484292262345543587 : Int) * 171926121669969423330443264 + (16501725605351143662015625 : Int) * 55016358934390215465741844480000) * (55016358934390215465741844480000 : Int) = (-27293603693578118320417345543587 : Int) * 55016358934390215465741844480000 * 171926121669969423330443264 := rfl
  have hBridge77 : ((q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.hi)) = N3.frac (-27293603693578118320417345543587) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55016358934390215465741844480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-545467479244 : Int) * 55016358934390215465741844480000 ≤ (-27293603693685905632155078767841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7312617476670404062321661968384 rfl
  have hInt80 : (-27293603693685905632155078767841 : Int) * 1099511627776 < ((-545467479244 : Int)+1) * 55016358934390215465741844480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47703741457719811403420182511615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.lo))) = N3.frac (-545467479244) 1099511627776 := root129_rdn_cert (-545467479244 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55016358934390215465741844480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-545467479241 : Int)-1) * 55016358934390215465741844480000 < (-27293603693578118320417345543587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15793302190244181730790356287487 rfl
  have hInt84 : (-27293603693578118320417345543587 : Int) * 1099511627776 ≤ (-545467479241 : Int) * 55016358934390215465741844480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39223056744146033734951488192512 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.hi))) = N3.frac (-545467479241) 1099511627776 := root129_rup_cert (-545467479241 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P01.g.lo = N3.frac (-136366869811) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-545467479244 : Int) * 274877906944 = (-136366869811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.lo))) = q11EdgeS000G035082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P01.g.hi = N3.frac (-545467479241) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-545467479241 : Int) * 1099511627776 = (-545467479241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P01AtanValue.hi))) = q11EdgeS000G035082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P01.l.lo = N3.frac (1557487293569) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557487293569 : Int) * 2199023255552 = (1557487293569 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.lo) = q11EdgeS000G035082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P01.l.hi = N3.frac (1557487293571) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557487293571 : Int) * 2199023255552 = (1557487293571 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P01LogValue.hi) = q11EdgeS000G035082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P01.a.lo = N3.frac (1693355830347) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693355830347 : Int) * 1099511627776 = (1693355830347 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G035082P01AtanValue.lo = q11EdgeS000G035082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P01.a.hi = N3.frac (1693355830349) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693355830349 : Int) * 1099511627776 = (1693355830349 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G035082P01AtanValue.hi = q11EdgeS000G035082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P01_exact : edge (q11EdgeS000G035082X - pinnedEdge 1) q11EdgeS000G035082Y = q11EdgeS000G035082P01 := by
  rw [q11EdgeS000G035082P01U_exact]
  exact q11EdgeS000G035082P01AtU_exact

end Li2Lean.P0.Q11Data
end
