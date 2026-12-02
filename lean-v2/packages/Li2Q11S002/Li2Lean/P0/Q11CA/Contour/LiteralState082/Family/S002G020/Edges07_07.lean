/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P07U : Rat := ((199030157468423434067 : Rat) / 157182083227396930625)
def q11EdgeS002G020082P07LogArgument : Rat := ((40376743840154216576989221246121096160489 : Rat) / 24706207287704335498597347807671062890625)
def q11EdgeS002G020082P07AtanArgument : Rat := ((199030157468423434067 : Rat) / 27635850959375000000)
theorem q11EdgeS002G020082P07U_exact : q11EdgeS002G020082X - pinnedEdge 7 = q11EdgeS002G020082P07U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (36 : Int) * 1257456665819175445000) * (157182083227396930625 : Int) = (199030157468423434067 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 7) = N3.frac (199030157468423434067) (157182083227396930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P07U = N3.frac (199030157468423434067) (157182083227396930625) := rfl
  have hInt9 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199030157468423434067 : Int) * 157182083227396930625 = (199030157468423434067 : Int) * 157182083227396930625 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 7) = q11EdgeS002G020082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P07LogArgument_exact : q11EdgeS002G020082P07U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P07LogArgument := by
  have hBridge1 : q11EdgeS002G020082P07U = N3.frac (199030157468423434067) (157182083227396930625) := rfl
  have hInt2 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199030157468423434067 : Int) * (199030157468423434067 : Int) * (24706207287704335498597347807671062890625 : Int) = (39613003581905428469088830621121096160489 : Int) * 157182083227396930625 * 157182083227396930625 := rfl
  have hBridge6 : (q11EdgeS002G020082P07U * q11EdgeS002G020082P07U) = N3.frac (39613003581905428469088830621121096160489) (24706207287704335498597347807671062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07U ^ 2) = (q11EdgeS002G020082P07U * q11EdgeS002G020082P07U) := pow_two q11EdgeS002G020082P07U
  have hBridge8 : (q11EdgeS002G020082P07U ^ 2) = N3.frac (39613003581905428469088830621121096160489) (24706207287704335498597347807671062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39613003581905428469088830621121096160489 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 24706207287704335498597347807671062890625) * (24706207287704335498597347807671062890625 : Int) = (40376743840154216576989221246121096160489 : Int) * 24706207287704335498597347807671062890625 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P07U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P07LogArgument = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := rfl
  have hInt23 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40376743840154216576989221246121096160489 : Int) * 24706207287704335498597347807671062890625 = (40376743840154216576989221246121096160489 : Int) * 24706207287704335498597347807671062890625 := rfl
  have hBridge26 : ((q11EdgeS002G020082P07U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P07AtanArgument_exact : q11EdgeS002G020082P07U / q11EdgeS002G020082Y = q11EdgeS002G020082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P07U = N3.frac (199030157468423434067) (157182083227396930625) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27635850959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199030157468423434067 : Int) * 251491333163835089 * (27635850959375000000 : Int) = (199030157468423434067 : Int) * 157182083227396930625 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P07U / q11EdgeS002G020082Y) = N3.frac (199030157468423434067) (27635850959375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P07AtanArgument = N3.frac (199030157468423434067) (27635850959375000000) := rfl
  have hInt10 : (27635850959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27635850959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199030157468423434067 : Int) * 27635850959375000000 = (199030157468423434067 : Int) * 27635850959375000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P07U / q11EdgeS002G020082Y) = q11EdgeS002G020082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P07LogK : Int := 1
def q11EdgeS002G020082P07LogDown : Rat := ((898452336835 : Rat) / 1099511627776)
def q11EdgeS002G020082P07LogUp : Rat := ((224613084209 : Rat) / 274877906944)
def q11EdgeS002G020082P07LogY : Rat := ((-201059290941 : Rat) / 1997963964611)
theorem q11EdgeS002G020082P07LogK_exact : logRed q11EdgeS002G020082P07LogArgument = q11EdgeS002G020082P07LogK := by
  have hBridge1 : q11EdgeS002G020082P07LogArgument = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := rfl
  have hInt2 : (24706207287704335498597347807671062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10031493791924278673958667306271248931466 : Int) * 40376743840154216576989221246121096160489 + (16394222328580629243061307282605475588635 : Int) * 24706207287704335498597347807671062890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P07LogArgument.num = (40376743840154216576989221246121096160489 : Int) ∧ q11EdgeS002G020082P07LogArgument.den = (24706207287704335498597347807671062890625 : Nat) := N3.canonical hInt2 (-10031493791924278673958667306271248931466) (16394222328580629243061307282605475588635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40376743840154216576989221246121096160489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40376743840154216576989221246121096160489 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40376743840154216576989221246121096160489 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24706207287704335498597347807671062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24706207287704335498597347807671062890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24706207287704335498597347807671062890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40376743840154216576989221246121096160489 : Int) * 1 * (24706207287704335498597347807671062890625 : Int) = (40376743840154216576989221246121096160489 : Int) * 24706207287704335498597347807671062890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P07LogArgument / pow2z (0 : Int)) = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24706207287704335498597347807671062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24706207287704335498597347807671062890624 rfl
  have hInt41 : (4 : Int) * 24706207287704335498597347807671062890625 < (40376743840154216576989221246121096160489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22305402369645307736578272507679036918966 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40376743840154216576989221246121096160489 : Int) - (Nat.log2 24706207287704335498597347807671062890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G020082P07LogDown_exact : rdn (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK) = q11EdgeS002G020082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogArgument = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := rfl
  have hInt10 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49412414575408670997194695615342125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40376743840154216576989221246121096160489 : Int) * 1 * (49412414575408670997194695615342125781250 : Int) = (40376743840154216576989221246121096160489 : Int) * 24706207287704335498597347807671062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK) = N3.frac (40376743840154216576989221246121096160489) (49412414575408670997194695615342125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49412414575408670997194695615342125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898452336835 : Int) * 49412414575408670997194695615342125781250 ≤ (40376743840154216576989221246121096160489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46809036884197472458548379252121598798714 rfl
  have hInt18 : (40376743840154216576989221246121096160489 : Int) * 1099511627776 < ((898452336835 : Int)+1) * 49412414575408670997194695615342125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2603377691211198538646316363220526982535 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK)) = N3.frac (898452336835) 1099511627776 := root129_rdn_cert (898452336835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P07LogDown = N3.frac (898452336835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898452336835 : Int) * 1099511627776 = (898452336835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK)) = q11EdgeS002G020082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P07LogUp_exact : rup (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK) = q11EdgeS002G020082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogArgument = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := rfl
  have hInt10 : (24706207287704335498597347807671062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49412414575408670997194695615342125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40376743840154216576989221246121096160489 : Int) * 1 * (49412414575408670997194695615342125781250 : Int) = (40376743840154216576989221246121096160489 : Int) * 24706207287704335498597347807671062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK) = N3.frac (40376743840154216576989221246121096160489) (49412414575408670997194695615342125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49412414575408670997194695615342125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898452336836 : Int)-1) * 49412414575408670997194695615342125781250 < (40376743840154216576989221246121096160489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46809036884197472458548379252121598798713 rfl
  have hInt18 : (40376743840154216576989221246121096160489 : Int) * 1099511627776 ≤ (898452336836 : Int) * 49412414575408670997194695615342125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2603377691211198538646316363220526982536 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK)) = N3.frac (898452336836) 1099511627776 := root129_rup_cert (898452336836 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P07LogUp = N3.frac (224613084209) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898452336836 : Int) * 274877906944 = (224613084209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P07LogArgument / pow2z q11EdgeS002G020082P07LogK)) = q11EdgeS002G020082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P07LogY_exact : logCoordinate q11EdgeS002G020082P07LogDown = q11EdgeS002G020082P07LogY := by
  have hBridge1 : q11EdgeS002G020082P07LogDown = N3.frac (898452336835) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((898452336835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201059290941 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P07LogDown - (1 : Rat)) = N3.frac (-201059290941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((898452336835 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997963964611 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P07LogDown + (1 : Rat)) = N3.frac (1997963964611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201059290941 : Int) * 1099511627776 * (1997963964611 : Int) = (-201059290941 : Int) * 1099511627776 * (1997963964611 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P07LogDown - (1 : Rat)) / (q11EdgeS002G020082P07LogDown + (1 : Rat))) = N3.frac (-201059290941) (1997963964611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P07LogDown = ((q11EdgeS002G020082P07LogDown - (1 : Rat)) / (q11EdgeS002G020082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P07LogDown = N3.frac (-201059290941) (1997963964611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt23 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201059290941 : Int) * 1997963964611 = (-201059290941 : Int) * 1997963964611 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P07LogDown = q11EdgeS002G020082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P07LogH0 : Rat := ((391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052 : Rat) / 390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385)
def q11EdgeS002G020082P07LogH1 : Rat := ((98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921 : Rat) / 293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555)
def q11EdgeS002G020082P07LogH2 : Rat := ((4933686343607623981327452906606563355788582876347611118050072617514565657952 : Rat) / 24489878783187464551937695261105189382438720087531051395270623696895296576985)
def q11EdgeS002G020082P07LogH3 : Rat := ((176676460900968452224907712042390349142889439350631 : Rat) / 1226990864376939882566333200123822404095859079288157)
def q11EdgeS002G020082P07LogH4 : Rat := ((44274283588988437026183860 : Rat) / 395194140384526420777750779)
def q11EdgeS002G020082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P07LogP1 : Rat := ((40424838473697684665481 : Rat) / 3991860003884105260381321)
def q11EdgeS002G020082P07LogP2 : Rat := ((1634167565624548551543803691593473334872961361 : Rat) / 15934946290609608864497833767841849403842325705041)
def q11EdgeS002G020082P07LogP3 : Rat := ((66060959879328136211067042287712749307959826329078977291781123479641 : Rat) / 63610074761525881953084922756117375019321350876704029598105516095831939161)
def q11EdgeS002G020082P07LogP4 : Rat := ((2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321 : Rat) / 253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681)
def q11EdgeS002G020082P07LogP5 : Rat := ((107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401 : Rat) / 1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601)
def q11EdgeS002G020082P07LogP6 : Rat := ((4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881 : Rat) / 4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921)
theorem q11EdgeS002G020082P07LogH6_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 6 0 = q11EdgeS002G020082P07LogH6 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P07LogH5_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 5 1 = q11EdgeS002G020082P07LogH5 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40424838473697684665481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3991860003884105260381321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH6)) = q11EdgeS002G020082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 5 0 q11EdgeS002G020082P07LogH6 q11EdgeS002G020082P07LogH5 q11EdgeS002G020082P07LogH6_exact hBridge32
theorem q11EdgeS002G020082P07LogH4_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 4 2 = q11EdgeS002G020082P07LogH4 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH4 = N3.frac (44274283588988437026183860) (395194140384526420777750779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43910460042725157864194531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40424838473697684665481 : Int) * (1 : Int) * (43910460042725157864194531 : Int) = (40424838473697684665481 : Int) * 3991860003884105260381321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH5) = N3.frac (40424838473697684665481) (43910460042725157864194531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43910460042725157864194531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395194140384526420777750779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43910460042725157864194531 + (40424838473697684665481 : Int) * 9) * (395194140384526420777750779 : Int) = (44274283588988437026183860 : Int) * 9 * 43910460042725157864194531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH5)) = N3.frac (44274283588988437026183860) (395194140384526420777750779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395194140384526420777750779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395194140384526420777750779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44274283588988437026183860 : Int) * 395194140384526420777750779 = (44274283588988437026183860 : Int) * 395194140384526420777750779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH5)) = q11EdgeS002G020082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 4 1 q11EdgeS002G020082P07LogH5 q11EdgeS002G020082P07LogH4 q11EdgeS002G020082P07LogH5_exact hBridge32
theorem q11EdgeS002G020082P07LogH3_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 3 3 = q11EdgeS002G020082P07LogH3 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH3 = N3.frac (176676460900968452224907712042390349142889439350631) (1226990864376939882566333200123822404095859079288157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P07LogH4 = N3.frac (44274283588988437026183860) (395194140384526420777750779) := rfl
  have hInt19 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395194140384526420777750779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175284409196705697509476171446260343442265582755451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40424838473697684665481 : Int) * (44274283588988437026183860 : Int) * (175284409196705697509476171446260343442265582755451 : Int) = (198864529180393530775934370875715100089122370740 : Int) * 3991860003884105260381321 * 395194140384526420777750779 := rfl
  have hBridge23 : ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH4) = N3.frac (198864529180393530775934370875715100089122370740) (175284409196705697509476171446260343442265582755451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175284409196705697509476171446260343442265582755451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1226990864376939882566333200123822404095859079288157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175284409196705697509476171446260343442265582755451 + (198864529180393530775934370875715100089122370740 : Int) * 7) * (1226990864376939882566333200123822404095859079288157 : Int) = (176676460900968452224907712042390349142889439350631 : Int) * 7 * 175284409196705697509476171446260343442265582755451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH4)) = N3.frac (176676460900968452224907712042390349142889439350631) (1226990864376939882566333200123822404095859079288157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1226990864376939882566333200123822404095859079288157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226990864376939882566333200123822404095859079288157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176676460900968452224907712042390349142889439350631 : Int) * 1226990864376939882566333200123822404095859079288157 = (176676460900968452224907712042390349142889439350631 : Int) * 1226990864376939882566333200123822404095859079288157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH4)) = q11EdgeS002G020082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 3 2 q11EdgeS002G020082P07LogH4 q11EdgeS002G020082P07LogH3 q11EdgeS002G020082P07LogH4_exact hBridge32
theorem q11EdgeS002G020082P07LogH2_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 2 4 = q11EdgeS002G020082P07LogH2 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH2 = N3.frac (4933686343607623981327452906606563355788582876347611118050072617514565657952) (24489878783187464551937695261105189382438720087531051395270623696895296576985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P07LogH3 = N3.frac (176676460900968452224907712042390349142889439350631) (1226990864376939882566333200123822404095859079288157) := rfl
  have hInt19 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1226990864376939882566333200123822404095859079288157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4897975756637492910387539052221037876487744017506210279054124739379059315397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40424838473697684665481 : Int) * (176676460900968452224907712042390349142889439350631 : Int) * (4897975756637492910387539052221037876487744017506210279054124739379059315397 : Int) = (7142117394026214187982770877105095860167771768280167799189575627101268511 : Int) * 3991860003884105260381321 * 1226990864376939882566333200123822404095859079288157 := rfl
  have hBridge23 : ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH3) = N3.frac (7142117394026214187982770877105095860167771768280167799189575627101268511) (4897975756637492910387539052221037876487744017506210279054124739379059315397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4897975756637492910387539052221037876487744017506210279054124739379059315397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24489878783187464551937695261105189382438720087531051395270623696895296576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4897975756637492910387539052221037876487744017506210279054124739379059315397 + (7142117394026214187982770877105095860167771768280167799189575627101268511 : Int) * 5) * (24489878783187464551937695261105189382438720087531051395270623696895296576985 : Int) = (4933686343607623981327452906606563355788582876347611118050072617514565657952 : Int) * 5 * 4897975756637492910387539052221037876487744017506210279054124739379059315397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH3)) = N3.frac (4933686343607623981327452906606563355788582876347611118050072617514565657952) (24489878783187464551937695261105189382438720087531051395270623696895296576985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24489878783187464551937695261105189382438720087531051395270623696895296576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24489878783187464551937695261105189382438720087531051395270623696895296576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4933686343607623981327452906606563355788582876347611118050072617514565657952 : Int) * 24489878783187464551937695261105189382438720087531051395270623696895296576985 = (4933686343607623981327452906606563355788582876347611118050072617514565657952 : Int) * 24489878783187464551937695261105189382438720087531051395270623696895296576985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH3)) = q11EdgeS002G020082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 2 3 q11EdgeS002G020082P07LogH3 q11EdgeS002G020082P07LogH2 q11EdgeS002G020082P07LogH3_exact hBridge32
theorem q11EdgeS002G020082P07LogH1_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 1 5 = q11EdgeS002G020082P07LogH1 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH1 = N3.frac (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921) (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P07LogH2 = N3.frac (4933686343607623981327452906606563355788582876347611118050072617514565657952) (24489878783187464551937695261105189382438720087531051395270623696895296576985) := rfl
  have hInt19 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24489878783187464551937695261105189382438720087531051395270623696895296576985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97760167614575979254177343904723933814527002556897979062872924230886855267490998702651244827132497185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40424838473697684665481 : Int) * (4933686343607623981327452906606563355788582876347611118050072617514565657952 : Int) * (97760167614575979254177343904723933814527002556897979062872924230886855267490998702651244827132497185 : Int) = (199443473520226332842711515030218355590861873603688301875636748138916868762620975790009251787554912 : Int) * 3991860003884105260381321 * 24489878783187464551937695261105189382438720087531051395270623696895296576985 := rfl
  have hBridge23 : ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH2) = N3.frac (199443473520226332842711515030218355590861873603688301875636748138916868762620975790009251787554912) (97760167614575979254177343904723933814527002556897979062872924230886855267490998702651244827132497185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97760167614575979254177343904723933814527002556897979062872924230886855267490998702651244827132497185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97760167614575979254177343904723933814527002556897979062872924230886855267490998702651244827132497185 + (199443473520226332842711515030218355590861873603688301875636748138916868762620975790009251787554912 : Int) * 3) * (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 : Int) = (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921 : Int) * 3 * 97760167614575979254177343904723933814527002556897979062872924230886855267490998702651244827132497185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH2)) = N3.frac (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921) (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921 : Int) * 293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 = (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921 : Int) * 293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH2)) = q11EdgeS002G020082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 1 4 q11EdgeS002G020082P07LogH2 q11EdgeS002G020082P07LogH1 q11EdgeS002G020082P07LogH2_exact hBridge32
theorem q11EdgeS002G020082P07LogH0_exact : hsum (q11EdgeS002G020082P07LogY ^ 2) 0 6 = q11EdgeS002G020082P07LogH0 := by
  have hBridge1 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt2 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge6 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge8 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P07LogH0 = N3.frac (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052) (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P07LogH1 = N3.frac (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921) (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555) := rfl
  have hInt19 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40424838473697684665481 : Int) * (98358498035136658252705478449814588881299588177709043968499834475303605873778861630021272582495161921 : Int) * (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) = (1325375465195303501381826432257698744006970856098477188937389568504498700933090191645129301162326955303012480218051271449667 : Int) * 3991860003884105260381321 * 293280502843727937762532031714171801443581007670693937188618772692660565802472996107953734481397491555 := rfl
  have hBridge23 : ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH1) = N3.frac (1325375465195303501381826432257698744006970856098477188937389568504498700933090191645129301162326955303012480218051271449667) (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 + (1325375465195303501381826432257698744006970856098477188937389568504498700933090191645129301162326955303012480218051271449667 : Int) * 1) * (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) = (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052 : Int) * 1 * 390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH1)) = N3.frac (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052) (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052 : Int) * 390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 = (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052 : Int) * 390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P07LogY ^ 2) * q11EdgeS002G020082P07LogH1)) = q11EdgeS002G020082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 0 5 q11EdgeS002G020082P07LogH1 q11EdgeS002G020082P07LogH0 q11EdgeS002G020082P07LogH1_exact hBridge32
theorem q11EdgeS002G020082P07LogP0_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P07LogP0 := by
  have hBridge1 : q11EdgeS002G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P07LogP1_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P07LogP1 := by
  have hBridge1 : q11EdgeS002G020082P07LogP1 = N3.frac (40424838473697684665481) (3991860003884105260381321) := rfl
  have hBridge2 : q11EdgeS002G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt4 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge8 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge10 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40424838473697684665481 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1 * 3991860003884105260381321 := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogP0 * (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40424838473697684665481 : Int) * 3991860003884105260381321 = (40424838473697684665481 : Int) * 3991860003884105260381321 := rfl
  have hBridge19 : (q11EdgeS002G020082P07LogP0 * (q11EdgeS002G020082P07LogY ^ 2)) = q11EdgeS002G020082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 0 q11EdgeS002G020082P07LogP0 q11EdgeS002G020082P07LogP1 q11EdgeS002G020082P07LogP0_exact hBridge19
theorem q11EdgeS002G020082P07LogP2_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P07LogP2 := by
  have hBridge1 : q11EdgeS002G020082P07LogP2 = N3.frac (1634167565624548551543803691593473334872961361) (15934946290609608864497833767841849403842325705041) := rfl
  have hBridge2 : q11EdgeS002G020082P07LogP1 = N3.frac (40424838473697684665481) (3991860003884105260381321) := rfl
  have hBridge3 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt4 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge8 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge10 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge9.trans hBridge8
  have hInt11 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15934946290609608864497833767841849403842325705041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40424838473697684665481 : Int) * (40424838473697684665481 : Int) * (15934946290609608864497833767841849403842325705041 : Int) = (1634167565624548551543803691593473334872961361 : Int) * 3991860003884105260381321 * 3991860003884105260381321 := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogP1 * (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (1634167565624548551543803691593473334872961361) (15934946290609608864497833767841849403842325705041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15934946290609608864497833767841849403842325705041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15934946290609608864497833767841849403842325705041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1634167565624548551543803691593473334872961361 : Int) * 15934946290609608864497833767841849403842325705041 = (1634167565624548551543803691593473334872961361 : Int) * 15934946290609608864497833767841849403842325705041 := rfl
  have hBridge19 : (q11EdgeS002G020082P07LogP1 * (q11EdgeS002G020082P07LogY ^ 2)) = q11EdgeS002G020082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 1 q11EdgeS002G020082P07LogP1 q11EdgeS002G020082P07LogP2 q11EdgeS002G020082P07LogP1_exact hBridge19
theorem q11EdgeS002G020082P07LogP3_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P07LogP3 := by
  have hBridge1 : q11EdgeS002G020082P07LogP3 = N3.frac (66060959879328136211067042287712749307959826329078977291781123479641) (63610074761525881953084922756117375019321350876704029598105516095831939161) := rfl
  have hBridge2 : q11EdgeS002G020082P07LogP2 = N3.frac (1634167565624548551543803691593473334872961361) (15934946290609608864497833767841849403842325705041) := rfl
  have hBridge3 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt4 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge8 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge10 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge9.trans hBridge8
  have hInt11 : (15934946290609608864497833767841849403842325705041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63610074761525881953084922756117375019321350876704029598105516095831939161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1634167565624548551543803691593473334872961361 : Int) * (40424838473697684665481 : Int) * (63610074761525881953084922756117375019321350876704029598105516095831939161 : Int) = (66060959879328136211067042287712749307959826329078977291781123479641 : Int) * 15934946290609608864497833767841849403842325705041 * 3991860003884105260381321 := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogP2 * (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (66060959879328136211067042287712749307959826329078977291781123479641) (63610074761525881953084922756117375019321350876704029598105516095831939161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63610074761525881953084922756117375019321350876704029598105516095831939161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63610074761525881953084922756117375019321350876704029598105516095831939161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66060959879328136211067042287712749307959826329078977291781123479641 : Int) * 63610074761525881953084922756117375019321350876704029598105516095831939161 = (66060959879328136211067042287712749307959826329078977291781123479641 : Int) * 63610074761525881953084922756117375019321350876704029598105516095831939161 := rfl
  have hBridge19 : (q11EdgeS002G020082P07LogP2 * (q11EdgeS002G020082P07LogY ^ 2)) = q11EdgeS002G020082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 2 q11EdgeS002G020082P07LogP2 q11EdgeS002G020082P07LogP3 q11EdgeS002G020082P07LogP2_exact hBridge19
theorem q11EdgeS002G020082P07LogP4_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P07LogP4 := by
  have hBridge1 : q11EdgeS002G020082P07LogP4 = N3.frac (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321) (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681) := rfl
  have hBridge2 : q11EdgeS002G020082P07LogP3 = N3.frac (66060959879328136211067042287712749307959826329078977291781123479641) (63610074761525881953084922756117375019321350876704029598105516095831939161) := rfl
  have hBridge3 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt4 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge8 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge10 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge9.trans hBridge8
  have hInt11 : (63610074761525881953084922756117375019321350876704029598105516095831939161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66060959879328136211067042287712749307959826329078977291781123479641 : Int) * (40424838473697684665481 : Int) * (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 : Int) = (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321 : Int) * 63610074761525881953084922756117375019321350876704029598105516095831939161 * 3991860003884105260381321 := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogP3 * (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321) (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321 : Int) * 253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 = (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321 : Int) * 253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 := rfl
  have hBridge19 : (q11EdgeS002G020082P07LogP3 * (q11EdgeS002G020082P07LogY ^ 2)) = q11EdgeS002G020082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 3 q11EdgeS002G020082P07LogP3 q11EdgeS002G020082P07LogP4 q11EdgeS002G020082P07LogP3_exact hBridge19
theorem q11EdgeS002G020082P07LogP5_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P07LogP5 := by
  have hBridge1 : q11EdgeS002G020082P07LogP5 = N3.frac (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401) (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601) := rfl
  have hBridge2 : q11EdgeS002G020082P07LogP4 = N3.frac (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321) (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681) := rfl
  have hBridge3 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt4 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge8 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge10 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge9.trans hBridge8
  have hInt11 : (253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2670503632539263196791290232294097795605585462983692965563277229629601037493756685798972321 : Int) * (40424838473697684665481 : Int) * (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 : Int) = (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401 : Int) * 253922513284612933127733360791490737180589617030903841721747855145160663032444152474418817732811681 * 3991860003884105260381321 := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogP4 * (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401) (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401 : Int) * 1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 = (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401 : Int) * 1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 := rfl
  have hBridge19 : (q11EdgeS002G020082P07LogP4 * (q11EdgeS002G020082P07LogY ^ 2)) = q11EdgeS002G020082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 4 q11EdgeS002G020082P07LogP4 q11EdgeS002G020082P07LogP5 q11EdgeS002G020082P07LogP4_exact hBridge19
theorem q11EdgeS002G020082P07LogP6_exact : (q11EdgeS002G020082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P07LogP6 := by
  have hBridge1 : q11EdgeS002G020082P07LogP6 = N3.frac (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881) (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921) := rfl
  have hBridge2 : q11EdgeS002G020082P07LogP5 = N3.frac (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401) (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601) := rfl
  have hBridge3 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hInt4 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge8 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge10 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge9.trans hBridge8
  have hInt11 : (1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107954677988822630994255470723803097616913651961450491171478767803132579486810523390766591197780569059990463151401 : Int) * (40424838473697684665481 : Int) * (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 : Int) = (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881 : Int) * 1013623124866576752813284650922779500922615817035761550418935200581250628724907723197745194225228418981352982758235543010601 * 3991860003884105260381321 := rfl
  have hBridge15 : (q11EdgeS002G020082P07LogP5 * (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881) (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881 : Int) * 4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 = (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881 : Int) * 4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 := rfl
  have hBridge19 : (q11EdgeS002G020082P07LogP5 * (q11EdgeS002G020082P07LogY ^ 2)) = q11EdgeS002G020082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07LogY ^ 2) 5 q11EdgeS002G020082P07LogP5 q11EdgeS002G020082P07LogP6 q11EdgeS002G020082P07LogP5_exact hBridge19
def q11EdgeS002G020082P07LogPositive : QI := ⟨((540079509515 : Rat) / 1099511627776), ((540079509517 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P07LogPositive_exact : logPos q11EdgeS002G020082P07LogArgument q11EdgeS002G020082P07LogK = q11EdgeS002G020082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P07LogArgument q11EdgeS002G020082P07LogK q11EdgeS002G020082P07LogDown q11EdgeS002G020082P07LogUp q11EdgeS002G020082P07LogY q11EdgeS002G020082P07LogH0 q11EdgeS002G020082P07LogP6 q11EdgeS002G020082P07LogPositive
    q11EdgeS002G020082P07LogDown_exact q11EdgeS002G020082P07LogUp_exact q11EdgeS002G020082P07LogY_exact q11EdgeS002G020082P07LogH0_exact q11EdgeS002G020082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P07LogDown = N3.frac (898452336835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P07LogUp = N3.frac (224613084209) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G020082P07LogY = N3.frac (-201059290941) (1997963964611) := rfl
  have hBridge7 : q11EdgeS002G020082P07LogH0 = N3.frac (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052) (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385) := rfl
  have hBridge8 : q11EdgeS002G020082P07LogP6 = N3.frac (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881) (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (898452336835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898452336834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997963964611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997963964610 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201059290941 : Int) * 1 < (0 : Int) * 1997963964611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201059290940 rfl
  have hBridge16 : q11EdgeS002G020082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082P07LogY) = N3.frac (201059290941) (1997963964611) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201059290941) (1997963964611))
  have hInt18 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201059290941 : Int) * (391570278538827353334496417037527806599214060414866674100227441792285990760022563622777029077875268263123910842138735330531052 : Int) * (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) = (-78728842556586497199049521604870372582408959554890629789642658613587371505697814331156609663740140507823854131543316309507038584102799932 : Int) * 1997963964611 * 390244903073632049833114590605270107855207089558768196911290052223781492059089473431131899776712941307820898361920684059081385 := rfl
  have hBridge22 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0) = N3.frac (-78728842556586497199049521604870372582408959554890629789642658613587371505697814331156609663740140507823854131543316309507038584102799932) (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78728842556586497199049521604870372582408959554890629789642658613587371505697814331156609663740140507823854131543316309507038584102799932 : Int) * (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) = (-157457685113172994398099043209740745164817919109781259579285317227174743011395628662313219327480281015647708263086632619014077168205599864 : Int) * 1 * 779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) = N3.frac (-157457685113172994398099043209740745164817919109781259579285317227174743011395628662313219327480281015647708263086632619014077168205599864) (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8084244931221043765254266315506382239602570408708777901089351215282163920164397140542977544462617149632623580588073425356151303815676079942136391490039912419731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201059290941 : Int) * (4364050420178201680789401586068590047945376366435143717949928378431223897080971269011475751478620615372110135250105233555508463741488881 : Int) * (8084244931221043765254266315506382239602570408708777901089351215282163920164397140542977544462617149632623580588073425356151303815676079942136391490039912419731 : Int) = (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * 1997963964611 * 4046241611166911987823661814025653203038899405120607252634442501848106181125899557953715382702916983542322439827405422924638189524784715357605383921 := rfl
  have hBridge32 : ((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) = N3.frac (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021) (8084244931221043765254266315506382239602570408708777901089351215282163920164397140542977544462617149632623580588073425356151303815676079942136391490039912419731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997963964611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201059290941 : Int) * (-201059290941 : Int) * (3991860003884105260381321 : Int) = (40424838473697684665481 : Int) * 1997963964611 * 1997963964611 := rfl
  have hBridge37 : (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) = N3.frac (40424838473697684665481) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082P07LogY ^ 2) = (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogY) := pow_two q11EdgeS002G020082P07LogY
  have hBridge39 : (q11EdgeS002G020082P07LogY ^ 2) = N3.frac (40424838473697684665481) (3991860003884105260381321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3991860003884105260381321 - (40424838473697684665481 : Int) * 1) * (3991860003884105260381321 : Int) = (3951435165410407575715840 : Int) * 1 * 3991860003884105260381321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2)) = N3.frac (3951435165410407575715840) (3991860003884105260381321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8084244931221043765254266315506382239602570408708777901089351215282163920164397140542977544462617149632623580588073425356151303815676079942136391490039912419731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3991860003884105260381321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8002377256701286740375638615240811187497832032235929815251401916725074169566940239675016208221673534469366109717181656693533571780086428036574415265489737482240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3951435165410407575715840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * 3991860003884105260381321 * (8002377256701286740375638615240811187497832032235929815251401916725074169566940239675016208221673534469366109717181656693533571780086428036574415265489737482240 : Int) = (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * 8084244931221043765254266315506382239602570408708777901089351215282163920164397140542977544462617149632623580588073425356151303815676079942136391490039912419731 * (3951435165410407575715840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))) = N3.frac (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021) (8002377256701286740375638615240811187497832032235929815251401916725074169566940239675016208221673534469366109717181656693533571780086428036574415265489737482240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8002377256701286740375638615240811187497832032235929815251401916725074169566940239675016208221673534469366109717181656693533571780086428036574415265489737482240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * (4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 : Int) = (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * 1 * 8002377256701286740375638615240811187497832032235929815251401916725074169566940239675016208221673534469366109717181656693533571780086428036574415265489737482240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2)))) = N3.frac (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021) (4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G020082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G020082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((224613084209 : Int) * 1099511627776 - (898452336835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082P07LogUp - q11EdgeS002G020082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898452336835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (898452336835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (898452336835 : Int) = (1 : Int) * 1099511627776 * (898452336835 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082P07LogUp - q11EdgeS002G020082P07LogDown) / q11EdgeS002G020082P07LogDown) = N3.frac (1) (898452336835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157457685113172994398099043209740745164817919109781259579285317227174743011395628662313219327480281015647708263086632619014077168205599864 : Int) * 4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 - (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * 779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235) * (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 : Int) = (-62218383402098622493811809479822930907914322273966213713267967112016611845092281384990728488625964332162679367455613432947884078492944252169511463269273796245193 : Int) * 779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 * 4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) = N3.frac (-62218383402098622493811809479822930907914322273966213713267967112016611845092281384990728488625964332162679367455613432947884078492944252169511463269273796245193) (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62218383402098622493811809479822930907914322273966213713267967112016611845092281384990728488625964332162679367455613432947884078492944252169511463269273796245193 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240) * (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 : Int) = (14432371909941973896446090744631064315016589331428962859692687971137707790027198316579587768247412768930855484632786894305834690845813802571069905756405221603700831468548078983 : Int) * 308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogK : Rat) * L2.lo)) = N3.frac (14432371909941973896446090744631064315016589331428962859692687971137707790027198316579587768247412768930855484632786894305834690845813802571069905756405221603700831468548078983) (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157457685113172994398099043209740745164817919109781259579285317227174743011395628662313219327480281015647708263086632619014077168205599864 : Int) * 4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 + (877432883111802348804011504042651498831506566134828987794443093909115794681914843011040280584306593247461548660345767954303732084587962337495527021 : Int) * 779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235) * (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 : Int) = (-62218383401963497829812591918107113136291753943146161702083203447896267608630277552609713602802264128952696152095504354454190830227981477428484917069299485083959 : Int) * 779695253714229309940004348359975638840917130595271049378420997407591706852943418215240639751153693869044793432302725475407392133308866235 * 4001188628350643370187819307620405593748916016117964907625700958362537084783470119837508104110836767234683054858590828346766785890043214018287207632744868741120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) = N3.frac (-62218383401963497829812591918107113136291753943146161702083203447896267608630277552609713602802264128952696152095504354454190830227981477428484917069299485083959) (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898452336835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (61618304876599907900892417337354246143733306648216659577435794758783071105665439845497624803306886215414119044822298756540208502706665495881622997544270978613248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62218383401963497829812591918107113136291753943146161702083203447896267608630277552609713602802264128952696152095504354454190830227981477428484917069299485083959 : Int) * 898452336835 + (1 : Int) * 308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240) * (61618304876599907900892417337354246143733306648216659577435794758783071105665439845497624803306886215414119044822298756540208502706665495881622997544270978613248 : Int) = (-12443676680324116846156074097340985555421087190975657757682758318111253894216596419822592477998959644626992141657508180314437458545798979871197977917618465453323 : Int) * 308091524382999539504462086686771230718666533241083297887178973793915355528327199227488124016534431077070595224111493782701042513533327479408114987721354893066240 * 898452336835 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogUp - q11EdgeS002G020082P07LogDown) / q11EdgeS002G020082P07LogDown)) = N3.frac (-12443676680324116846156074097340985555421087190975657757682758318111253894216596419822592477998959644626992141657508180314437458545798979871197977917618465453323) (61618304876599907900892417337354246143733306648216659577435794758783071105665439845497624803306886215414119044822298756540208502706665495881622997544270978613248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61618304876599907900892417337354246143733306648216659577435794758783071105665439845497624803306886215414119044822298756540208502706665495881622997544270978613248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12443676680324116846156074097340985555421087190975657757682758318111253894216596419822592477998959644626992141657508180314437458545798979871197977917618465453323 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 61618304876599907900892417337354246143733306648216659577435794758783071105665439845497624803306886215414119044822298756540208502706665495881622997544270978613248) * (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 : Int) = (14432371909987563177846726513283122217382593169565130019304660975927196169686515167210508317083118841571771048519868704537307410132547510628113230817699281019326033169495016057 : Int) * 61618304876599907900892417337354246143733306648216659577435794758783071105665439845497624803306886215414119044822298756540208502706665495881622997544270978613248 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogUp - q11EdgeS002G020082P07LogDown) / q11EdgeS002G020082P07LogDown)) + ((q11EdgeS002G020082P07LogK : Rat) * L2.hi)) = N3.frac (14432371909987563177846726513283122217382593169565130019304660975927196169686515167210508317083118841571771048519868704537307410132547510628113230817699281019326033169495016057) (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540079509515 : Int) * 29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 ≤ (14432371909941973896446090744631064315016589331428962859692687971137707790027198316579587768247412768930855484632786894305834690845813802571069905756405221603700831468548078983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5711476775096318797390115771840428735534551574647013038378000708186332021052769854243608027183163482889415219762861011918885413564081645203402808976687033707942869916144631808 rfl
  have hInt115 : (14432371909941973896446090744631064315016589331428962859692687971137707790027198316579587768247412768930855484632786894305834690845813802571069905756405221603700831468548078983 : Int) * 1099511627776 < ((540079509515 : Int)+1) * 29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23670420615555340167192526467422269506525779125376952595698973568729728953862467498841730948392706180069740361149871473156210956516229889621742434450718790292057130083855368191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogK : Rat) * L2.lo))) = N3.frac (540079509515) 1099511627776 := root129_rdn_cert (540079509515 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540079509517 : Int)-1) * 29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 < (14432371909987563177846726513283122217382593169565130019304660975927196169686515167210508317083118841571771048519868704537307410132547510628113230817699281019326033169495016057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26455524386395815024720611135226692286835000477217890439361238964722429807486837748832754571308464608388502664937429455537478071531842710277183806622206060644433612751327199231 rfl
  have hInt119 : (14432371909987563177846726513283122217382593169565130019304660975927196169686515167210508317083118841571771048519868704537307410132547510628113230817699281019326033169495016057 : Int) * 1099511627776 ≤ (540079509517 : Int) * 29381897390651658964582642239262698242060330700023965634076974276916060974915237353085338975575869662959155580912732485075096370080311534825145243427405824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2926373004255843939862031104036005955225330222806075194715735312193631167428399604252584404267405054570652915975303029537618298548468824547961436805199763355566387248672800768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogUp - q11EdgeS002G020082P07LogDown) / q11EdgeS002G020082P07LogDown)) + ((q11EdgeS002G020082P07LogK : Rat) * L2.hi))) = N3.frac (540079509517) 1099511627776 := root129_rup_cert (540079509517 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082P07LogPositive.lo = N3.frac (540079509515) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G020082P07LogPositive.hi = N3.frac (540079509517) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540079509515 : Int) * 1099511627776 = (540079509515 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogK : Rat) * L2.lo))) = q11EdgeS002G020082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540079509517 : Int) * 1099511627776 = (540079509517 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082P07LogY * q11EdgeS002G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P07LogY) * q11EdgeS002G020082P07LogP6) / ((1 : Rat) - (q11EdgeS002G020082P07LogY ^ 2))))) + ((q11EdgeS002G020082P07LogUp - q11EdgeS002G020082P07LogDown) / q11EdgeS002G020082P07LogDown)) + ((q11EdgeS002G020082P07LogK : Rat) * L2.hi))) = q11EdgeS002G020082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082P07LogValue : QI := ⟨((540079509515 : Rat) / 1099511627776), ((540079509517 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P07LogValue_exact : logI q11EdgeS002G020082P07LogArgument = q11EdgeS002G020082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P07LogArgument q11EdgeS002G020082P07LogK q11EdgeS002G020082P07LogPositive q11EdgeS002G020082P07LogValue q11EdgeS002G020082P07LogK_exact q11EdgeS002G020082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P07LogArgument = N3.frac (40376743840154216576989221246121096160489) (24706207287704335498597347807671062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24706207287704335498597347807671062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24706207287704335498597347807671062890624 rfl
  have hInt7 : (0 : Int) * 24706207287704335498597347807671062890625 < (40376743840154216576989221246121096160489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40376743840154216576989221246121096160488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P07LogPositive.lo = N3.frac (540079509515) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082P07LogPositive.hi = N3.frac (540079509517) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082P07LogValue.lo = N3.frac (540079509515) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082P07LogValue.hi = N3.frac (540079509517) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540079509515 : Int) * 1099511627776 = (540079509515 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082P07LogPositive.lo = q11EdgeS002G020082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (540079509517 : Int) * 1099511627776 = (540079509517 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082P07LogPositive.hi = q11EdgeS002G020082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P07AtanMagnitude : Rat := ((199030157468423434067 : Rat) / 27635850959375000000)
def q11EdgeS002G020082P07AtanReduced : Rat := ((27635850959375000000 : Rat) / 199030157468423434067)
def q11EdgeS002G020082P07AtanRatio : Rat := ((-88486753630923434067 : Rat) / 823756480833068736268)
def q11EdgeS002G020082P07AtanDown : Rat := ((-59053990339 : Rat) / 549755813888)
def q11EdgeS002G020082P07AtanUp : Rat := ((-118107980677 : Rat) / 1099511627776)
def q11EdgeS002G020082P07AtanIndex : Nat := 1
theorem q11EdgeS002G020082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P07AtanArgument = q11EdgeS002G020082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P07AtanArgument = N3.frac (199030157468423434067) (27635850959375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27635850959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27635850959374999999 rfl
  have hInt5 : (0 : Int) * 27635850959375000000 ≤ (199030157468423434067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199030157468423434067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P07AtanMagnitude = N3.frac (199030157468423434067) (27635850959375000000) := rfl
  have hInt8 : (27635850959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27635850959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199030157468423434067 : Int) * 27635850959375000000 = (199030157468423434067 : Int) * 27635850959375000000 := rfl
  have hBridge11 : q11EdgeS002G020082P07AtanArgument = q11EdgeS002G020082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P07AtanMagnitude = q11EdgeS002G020082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P07AtanMagnitude = N3.frac (199030157468423434067) (27635850959375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27635850959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27635850959374999999 rfl
  have hInt5 : (1 : Int) * 27635850959375000000 < (199030157468423434067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171394306509048434066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27635850959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27635850959375000000 * (199030157468423434067 : Int) = (27635850959375000000 : Int) * 1 * (199030157468423434067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P07AtanMagnitude) = N3.frac (27635850959375000000) (199030157468423434067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P07AtanReduced = N3.frac (27635850959375000000) (199030157468423434067) := rfl
  have hInt14 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27635850959375000000 : Int) * 199030157468423434067 = (27635850959375000000 : Int) * 199030157468423434067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P07AtanMagnitude) = q11EdgeS002G020082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P07AtanIndex_exact : atIdx q11EdgeS002G020082P07AtanReduced = q11EdgeS002G020082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P07AtanReduced = N3.frac (27635850959375000000) (199030157468423434067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199030157468423434067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199030157468423434066 rfl
  have hInt12 : (1 : Int) * 199030157468423434067 ≤ (27635850959375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22056650206576565933 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G020082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (199030157468423434067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199030157468423434066 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (27635850959375000000 : Int) * 8 < (3 : Int) * 199030157468423434067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376003664730270302200 rfl
  have hBridge25 : q11EdgeS002G020082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G020082P07AtanIndex]
theorem q11EdgeS002G020082P07AtanRatio_exact : (q11EdgeS002G020082P07AtanReduced - (q11EdgeS002G020082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P07AtanReduced * ((q11EdgeS002G020082P07AtanIndex : Rat) / 4)) = q11EdgeS002G020082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P07AtanReduced = N3.frac (27635850959375000000) (199030157468423434067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G020082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G020082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796120629873693736268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27635850959375000000 : Int) * 4 - (1 : Int) * 199030157468423434067) * (796120629873693736268 : Int) = (-88486753630923434067 : Int) * 199030157468423434067 * 4 := rfl
  have hBridge16 : (q11EdgeS002G020082P07AtanReduced - ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-88486753630923434067) (796120629873693736268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27635850959375000000 : Int) * (1 : Int) * (199030157468423434067 : Int) = (6908962739843750000 : Int) * 199030157468423434067 * 4 := rfl
  have hBridge22 : (q11EdgeS002G020082P07AtanReduced * ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (6908962739843750000) (199030157468423434067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199030157468423434067 + (6908962739843750000 : Int) * 1) * (199030157468423434067 : Int) = (205939120208267184067 : Int) * 1 * 199030157468423434067 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P07AtanReduced * ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (205939120208267184067) (199030157468423434067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (796120629873693736268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199030157468423434067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (823756480833068736268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205939120208267184067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-88486753630923434067 : Int) * 199030157468423434067 * (823756480833068736268 : Int) = (-88486753630923434067 : Int) * 796120629873693736268 * (205939120208267184067 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P07AtanReduced - ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P07AtanReduced * ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-88486753630923434067) (823756480833068736268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P07AtanRatio = N3.frac (-88486753630923434067) (823756480833068736268) := rfl
  have hInt35 : (823756480833068736268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (823756480833068736268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-88486753630923434067 : Int) * 823756480833068736268 = (-88486753630923434067 : Int) * 823756480833068736268 := rfl
  have hBridge38 : ((q11EdgeS002G020082P07AtanReduced - ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P07AtanReduced * ((q11EdgeS002G020082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P07AtanDown_exact : rdn q11EdgeS002G020082P07AtanRatio = q11EdgeS002G020082P07AtanDown := by
  have hBridge1 : q11EdgeS002G020082P07AtanRatio = N3.frac (-88486753630923434067) (823756480833068736268) := rfl
  have hInt2 : 0 < (823756480833068736268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-118107980678 : Int) * 823756480833068736268 ≤ (-88486753630923434067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258856325555839984712 rfl
  have hInt4 : (-88486753630923434067 : Int) * 1099511627776 < ((-118107980678 : Int)+1) * 823756480833068736268 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564900155277228751555 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P07AtanRatio) = N3.frac (-118107980678) 1099511627776 := root129_rdn_cert (-118107980678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118107980678 : Int) * 549755813888 = (-59053990339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P07AtanRatio) = q11EdgeS002G020082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P07AtanUp_exact : rup q11EdgeS002G020082P07AtanRatio = q11EdgeS002G020082P07AtanUp := by
  have hBridge1 : q11EdgeS002G020082P07AtanRatio = N3.frac (-88486753630923434067) (823756480833068736268) := rfl
  have hInt2 : 0 < (823756480833068736268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-118107980677 : Int)-1) * 823756480833068736268 < (-88486753630923434067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258856325555839984711 rfl
  have hInt4 : (-88486753630923434067 : Int) * 1099511627776 ≤ (-118107980677 : Int) * 823756480833068736268 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 564900155277228751556 rfl
  have hBridge5 : (rup q11EdgeS002G020082P07AtanRatio) = N3.frac (-118107980677) 1099511627776 := root129_rup_cert (-118107980677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P07AtanUp = N3.frac (-118107980677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118107980677 : Int) * 1099511627776 = (-118107980677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P07AtanRatio) = q11EdgeS002G020082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P07AtanH0 : Rat := ((8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G020082P07AtanH1 : Rat := ((9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G020082P07AtanH2 : Rat := ((18975360319941729807519438298808882932390758056553202064055646577311573117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G020082P07AtanH3 : Rat := ((8962650031028782362507905482564819334324295349999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G020082P07AtanH4 : Rat := ((3293159639965601882427695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G020082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P07AtanP1 : Rat := ((3487373774958705334921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G020082P07AtanP2 : Rat := ((12161775846269730760913879442913986782076241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G020082P07AtanP3 : Rat := ((42412658143207274171584277879462404608951606730009303667661711961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G020082P07AtanP4 : Rat := ((147908791734909825822083994473357700997842495223449308551380113290885126056498736690081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G020082P07AtanP5 : Rat := ((515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G020082P07AtanP6 : Rat := ((1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G020082P07AtanH6_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 6 0 = q11EdgeS002G020082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P07AtanH5_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 5 1 = q11EdgeS002G020082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3487373774958705334921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH6)) = q11EdgeS002G020082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P07AtanDown ^ 2) 5 0 q11EdgeS002G020082P07AtanH6 q11EdgeS002G020082P07AtanH5 q11EdgeS002G020082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a763c6f085155e6 : q11EdgeS002G020082P07AtanH4 = N3.frac (3293159639965601882427695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanH4_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 4 2 = q11EdgeS002G020082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH4 = N3.frac (3293159639965601882427695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a763c6f085155e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3487373774958705334921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3487373774958705334921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH5) = N3.frac (-3487373774958705334921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3487373774958705334921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293159639965601882427695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH5)) = N3.frac (3293159639965601882427695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293159639965601882427695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293159639965601882427695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH5)) = q11EdgeS002G020082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P07AtanDown ^ 2) 4 1 q11EdgeS002G020082P07AtanH5 q11EdgeS002G020082P07AtanH4 q11EdgeS002G020082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8049ec32033be8cb : q11EdgeS002G020082P07AtanH3 = N3.frac (8962650031028782362507905482564819334324295349999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanH3_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 3 3 = q11EdgeS002G020082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH3 = N3.frac (8962650031028782362507905482564819334324295349999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8049ec32033be8cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P07AtanH4 = N3.frac (3293159639965601882427695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a763c6f085155e6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3487373774958705334921 : Int) * (3293159639965601882427695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11484478565168491982484917123883121399541037095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH4) = N3.frac (-11484478565168491982484917123883121399541037095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11484478565168491982484917123883121399541037095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8962650031028782362507905482564819334324295349999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH4)) = N3.frac (8962650031028782362507905482564819334324295349999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8962650031028782362507905482564819334324295349999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8962650031028782362507905482564819334324295349999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH4)) = q11EdgeS002G020082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P07AtanDown ^ 2) 3 2 q11EdgeS002G020082P07AtanH4 q11EdgeS002G020082P07AtanH3 q11EdgeS002G020082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bcd09cce49b36c5 : q11EdgeS002G020082P07AtanH2 = N3.frac (18975360319941729807519438298808882932390758056553202064055646577311573117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanH2_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 2 4 = q11EdgeS002G020082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH2 = N3.frac (18975360319941729807519438298808882932390758056553202064055646577311573117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bcd09cce49b36c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P07AtanH3 = N3.frac (8962650031028782362507905482564819334324295349999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8049ec32033be8cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3487373774958705334921 : Int) * (8962650031028782362507905482564819334324295349999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-31256110672342602249940990284606324360743202860621893370974114212015079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH3) = N3.frac (-31256110672342602249940990284606324360743202860621893370974114212015079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-31256110672342602249940990284606324360743202860621893370974114212015079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18975360319941729807519438298808882932390758056553202064055646577311573117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH3)) = N3.frac (18975360319941729807519438298808882932390758056553202064055646577311573117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18975360319941729807519438298808882932390758056553202064055646577311573117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18975360319941729807519438298808882932390758056553202064055646577311573117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH3)) = q11EdgeS002G020082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P07AtanDown ^ 2) 2 3 q11EdgeS002G020082P07AtanH3 q11EdgeS002G020082P07AtanH2 q11EdgeS002G020082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_273155922453e3cf : q11EdgeS002G020082P07AtanH1 = N3.frac (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanH1_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 1 5 = q11EdgeS002G020082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH1 = N3.frac (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_273155922453e3cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P07AtanH2 = N3.frac (18975360319941729807519438298808882932390758056553202064055646577311573117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bcd09cce49b36c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3487373774958705334921 : Int) * (18975360319941729807519438298808882932390758056553202064055646577311573117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-66174173950156816909713746908799285735133109353470408015763246594004700662391932582902864918757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH2) = N3.frac (-66174173950156816909713746908799285735133109353470408015763246594004700662391932582902864918757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-66174173950156816909713746908799285735133109353470408015763246594004700662391932582902864918757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH2)) = N3.frac (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH2)) = q11EdgeS002G020082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P07AtanDown ^ 2) 1 4 q11EdgeS002G020082P07AtanH2 q11EdgeS002G020082P07AtanH1 q11EdgeS002G020082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcedce2ff22d5b36 : q11EdgeS002G020082P07AtanH0 = N3.frac (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanH0_exact : hsum (-q11EdgeS002G020082P07AtanDown ^ 2) 0 6 = q11EdgeS002G020082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge8 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (-3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P07AtanH0 = N3.frac (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fcedce2ff22d5b36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P07AtanH1 = N3.frac (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_273155922453e3cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3487373774958705334921 : Int) * (9570798585771136718895950591473359668820037684872834081393740882447650702761982423966008113252123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-33376951993430127423279299100648005869861460276062405970057765174496603715904871926829053141140922825356981879229287283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH1) = N3.frac (-33376951993430127423279299100648005869861460276062405970057765174496603715904871926829053141140922825356981879229287283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-33376951993430127423279299100648005869861460276062405970057765174496603715904871926829053141140922825356981879229287283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH1)) = N3.frac (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P07AtanDown ^ 2)) * q11EdgeS002G020082P07AtanH1)) = q11EdgeS002G020082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P07AtanDown ^ 2) 0 5 q11EdgeS002G020082P07AtanH1 q11EdgeS002G020082P07AtanH0 q11EdgeS002G020082P07AtanH1_exact hBridge33
theorem q11EdgeS002G020082P07AtanP0_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cee0a39d1b947b6b : q11EdgeS002G020082P07AtanP1 = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanP1_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP1 = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cee0a39d1b947b6b
  have hBridge2 : q11EdgeS002G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge10 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3487373774958705334921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07AtanP0 * (q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3487373774958705334921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3487373774958705334921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P07AtanP0 * (q11EdgeS002G020082P07AtanDown ^ 2)) = q11EdgeS002G020082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07AtanDown ^ 2) 0 q11EdgeS002G020082P07AtanP0 q11EdgeS002G020082P07AtanP1 q11EdgeS002G020082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d7b294575fa6e8e4 : q11EdgeS002G020082P07AtanP2 = N3.frac (12161775846269730760913879442913986782076241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanP2_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP2 = N3.frac (12161775846269730760913879442913986782076241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7b294575fa6e8e4
  have hBridge2 : q11EdgeS002G020082P07AtanP1 = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cee0a39d1b947b6b
  have hBridge3 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge10 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3487373774958705334921 : Int) * (3487373774958705334921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12161775846269730760913879442913986782076241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07AtanP1 * (q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (12161775846269730760913879442913986782076241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12161775846269730760913879442913986782076241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12161775846269730760913879442913986782076241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P07AtanP1 * (q11EdgeS002G020082P07AtanDown ^ 2)) = q11EdgeS002G020082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07AtanDown ^ 2) 1 q11EdgeS002G020082P07AtanP1 q11EdgeS002G020082P07AtanP2 q11EdgeS002G020082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ed0b96ff25b3391 : q11EdgeS002G020082P07AtanP3 = N3.frac (42412658143207274171584277879462404608951606730009303667661711961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanP3_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP3 = N3.frac (42412658143207274171584277879462404608951606730009303667661711961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ed0b96ff25b3391
  have hBridge2 : q11EdgeS002G020082P07AtanP2 = N3.frac (12161775846269730760913879442913986782076241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7b294575fa6e8e4
  have hBridge3 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge10 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12161775846269730760913879442913986782076241 : Int) * (3487373774958705334921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42412658143207274171584277879462404608951606730009303667661711961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07AtanP2 * (q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (42412658143207274171584277879462404608951606730009303667661711961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42412658143207274171584277879462404608951606730009303667661711961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42412658143207274171584277879462404608951606730009303667661711961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P07AtanP2 * (q11EdgeS002G020082P07AtanDown ^ 2)) = q11EdgeS002G020082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07AtanDown ^ 2) 2 q11EdgeS002G020082P07AtanP2 q11EdgeS002G020082P07AtanP3 q11EdgeS002G020082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7e7956eb4618f2b : q11EdgeS002G020082P07AtanP4 = N3.frac (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanP4_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP4 = N3.frac (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7e7956eb4618f2b
  have hBridge2 : q11EdgeS002G020082P07AtanP3 = N3.frac (42412658143207274171584277879462404608951606730009303667661711961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ed0b96ff25b3391
  have hBridge3 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge10 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42412658143207274171584277879462404608951606730009303667661711961 : Int) * (3487373774958705334921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07AtanP3 * (q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P07AtanP3 * (q11EdgeS002G020082P07AtanDown ^ 2)) = q11EdgeS002G020082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07AtanDown ^ 2) 3 q11EdgeS002G020082P07AtanP3 q11EdgeS002G020082P07AtanP4 q11EdgeS002G020082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e53ab3760c1d4b43 : q11EdgeS002G020082P07AtanP5 = N3.frac (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanP5_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP5 = N3.frac (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e53ab3760c1d4b43
  have hBridge2 : q11EdgeS002G020082P07AtanP4 = N3.frac (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7e7956eb4618f2b
  have hBridge3 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge10 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147908791734909825822083994473357700997842495223449308551380113290885126056498736690081 : Int) * (3487373774958705334921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07AtanP4 * (q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P07AtanP4 * (q11EdgeS002G020082P07AtanDown ^ 2)) = q11EdgeS002G020082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07AtanDown ^ 2) 4 q11EdgeS002G020082P07AtanP4 q11EdgeS002G020082P07AtanP5 q11EdgeS002G020082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0af2288caca134ca : q11EdgeS002G020082P07AtanP6 = N3.frac (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanP6_exact : (q11EdgeS002G020082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P07AtanP6 = N3.frac (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0af2288caca134ca
  have hBridge2 : q11EdgeS002G020082P07AtanP5 = N3.frac (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e53ab3760c1d4b43
  have hBridge3 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59053990339 : Int) * (-59053990339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3487373774958705334921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P07AtanDown ^ 2) = (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanDown) := pow_two q11EdgeS002G020082P07AtanDown
  have hBridge10 : (q11EdgeS002G020082P07AtanDown ^ 2) = N3.frac (3487373774958705334921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (515813241382153434544820873564043398260583456171548553742120250683398362705434684869652970662771496083618601 : Int) * (3487373774958705334921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P07AtanP5 * (q11EdgeS002G020082P07AtanDown ^ 2)) = N3.frac (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P07AtanP5 * (q11EdgeS002G020082P07AtanDown ^ 2)) = q11EdgeS002G020082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P07AtanDown ^ 2) 5 q11EdgeS002G020082P07AtanP5 q11EdgeS002G020082P07AtanP6 q11EdgeS002G020082P07AtanP5_exact hBridge19
def q11EdgeS002G020082P07AtanSeries : QI := ⟨((-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651 : Rat) / (45045 * 2 ^ 507)), ((-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G020082P07AtanShifted : QI := ⟨((248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G020082P07AtanPositive : QI := ⟨((2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G020082P07AtanValue : QI := ⟨((1575408764649 : Rat) / 1099511627776), ((1575408764651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1593673796a090b6 : q11EdgeS002G020082P07AtanSeries.lo = N3.frac (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6201b0d93cc54c86 : q11EdgeS002G020082P07AtanSeries.hi = N3.frac (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanSeries_exact : atser q11EdgeS002G020082P07AtanRatio = q11EdgeS002G020082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P07AtanRatio q11EdgeS002G020082P07AtanDown q11EdgeS002G020082P07AtanUp q11EdgeS002G020082P07AtanH0 q11EdgeS002G020082P07AtanP6 q11EdgeS002G020082P07AtanSeries
    q11EdgeS002G020082P07AtanDown_exact q11EdgeS002G020082P07AtanUp_exact q11EdgeS002G020082P07AtanH0_exact q11EdgeS002G020082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P07AtanDown = N3.frac (-59053990339) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G020082P07AtanUp = N3.frac (-118107980677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P07AtanH0 = N3.frac (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fcedce2ff22d5b36
  have hBridge7 : q11EdgeS002G020082P07AtanP6 = N3.frac (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0af2288caca134ca
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-59053990339 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59053990338 rfl
  have hBridge11 : q11EdgeS002G020082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-59053990339 : Int) * (8704411942119009582691720633507199791544621520342355047114155780151034656331316553260398631542137969679920841251210228877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-514030258736572219084525291906421136176818893149708926924787245271180208555843752919390359738378236332883120281533721528160336819303 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanH0) = N3.frac (-514030258736572219084525291906421136176818893149708926924787245271180208555843752919390359738378236332883120281533721528160336819303) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G020082P07AtanDown) = N3.frac (59053990339) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59053990339) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59053990339 : Int) * (1798833570772566305611597967412517803267963984063328522469715902034141590089556513736359173595391456065050154644907984693330465521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) = N3.frac (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) / (13 : Rat)) = N3.frac (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-514030258736572219084525291906421136176818893149708926924787245271180208555843752919390359738378236332883120281533721528160336819303 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanH0) - (((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) / (13 : Rat))) = N3.frac (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-514030258736572219084525291906421136176818893149708926924787245271180208555843752919390359738378236332883120281533721528160336819303 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (106228300309872003377824227853930863181851847743075752530109747298798867909306768506981475430536270941388614787950852103623897188611506601619 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2019629468511580942899099462379580559262823166985930125294842474212249141148841594429496589319118434448067065048744873994867856701161659020962179647773264981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanH0) + (((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) / (13 : Rat))) = N3.frac (-2019629468511580942899099462379580559262823166985930125294842474212249141148841594429496589319118434448067065048744873994867856701161659020962179647773264981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-118107980677 : Int) * 549755813888 - (-59053990339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G020082P07AtanUp - q11EdgeS002G020082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2019629468511580942899099462379580559262823166985930125294842474212249141148841594429496589319118434448067065048744873994867856701161659020962179647773264981 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanH0) + (((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P07AtanUp - q11EdgeS002G020082P07AtanDown)) = N3.frac (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G020082P07AtanSeries.lo = N3.frac (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1593673796a090b6
  have hBridge53 : q11EdgeS002G020082P07AtanSeries.hi = N3.frac (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6201b0d93cc54c86
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanH0) - (((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) / (13 : Rat))) = q11EdgeS002G020082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G020082P07AtanDown * q11EdgeS002G020082P07AtanH0) + (((-q11EdgeS002G020082P07AtanDown) * q11EdgeS002G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P07AtanUp - q11EdgeS002G020082P07AtanDown)) = q11EdgeS002G020082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_978243233683aa32 : q11EdgeS002G020082P07AtanShifted.lo = N3.frac (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7943d8c9b4832124 : q11EdgeS002G020082P07AtanShifted.hi = N3.frac (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanShifted_exact : atanS q11EdgeS002G020082P07AtanReduced = q11EdgeS002G020082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P07AtanReduced q11EdgeS002G020082P07AtanRatio q11EdgeS002G020082P07AtanIndex q11EdgeS002G020082P07AtanSeries q11EdgeS002G020082P07AtanShifted
    q11EdgeS002G020082P07AtanIndex_exact q11EdgeS002G020082P07AtanRatio_exact q11EdgeS002G020082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G020082P07AtanSeries.lo = N3.frac (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1593673796a090b6
  have hBridge9 : q11EdgeS002G020082P07AtanSeries.hi = N3.frac (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6201b0d93cc54c86
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2019629468512317105020246875362988881161850907867780358599701989177282801697622270584108085224871816072800681406368697095348356106239772628479257388522484651 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G020082P07AtanSeries.lo) = N3.frac (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2019629468494415517673393423553581530061647242151647214731323965241246855352171078075109828777331424143807422001760693805370327242137555741607499372917083221 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G020082P07AtanSeries.hi) = N3.frac (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G020082P07AtanShifted.lo = N3.frac (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_978243233683aa32
  have hBridge21 : q11EdgeS002G020082P07AtanShifted.hi = N3.frac (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7943d8c9b4832124
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G020082P07AtanSeries.lo) = q11EdgeS002G020082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G020082P07AtanSeries.hi) = q11EdgeS002G020082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G020082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_55d4ec245da5b46f : q11EdgeS002G020082P07AtanPositive.lo = N3.frac (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bc6852c085ecf38 : q11EdgeS002G020082P07AtanPositive.hi = N3.frac (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P07AtanPositive_exact : atanP q11EdgeS002G020082P07AtanMagnitude = q11EdgeS002G020082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P07AtanMagnitude q11EdgeS002G020082P07AtanReduced q11EdgeS002G020082P07AtanShifted q11EdgeS002G020082P07AtanPositive
    q11EdgeS002G020082P07AtanReduced_exact q11EdgeS002G020082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P07AtanMagnitude = N3.frac (199030157468423434067) (27635850959375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27635850959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27635850959374999999 rfl
  have hInt7 : (1 : Int) * 27635850959375000000 < (199030157468423434067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171394306509048434066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P07AtanShifted.lo = N3.frac (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_978243233683aa32
  have hBridge24 : q11EdgeS002G020082P07AtanShifted.hi = N3.frac (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7943d8c9b4832124
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (248336416522367901858505458172237900176835589413924799642248441843516746312298572662355781703164718206500616703921119143658108327788910257573761257599206617262507076474299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P07AtanShifted.hi) = N3.frac (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (248336416520660673447345883561320439830890406330495983796363424827790421389100487203025586729843106358420860335315885608249456815656946680597369751994518949634951326345797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P07AtanShifted.lo) = N3.frac (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P07AtanPositive.lo = N3.frac (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55d4ec245da5b46f
  have hBridge46 : q11EdgeS002G020082P07AtanPositive.hi = N3.frac (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bc6852c085ecf38
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P07AtanShifted.hi) = q11EdgeS002G020082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P07AtanShifted.lo) = q11EdgeS002G020082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P07AtanValue_exact : atanI q11EdgeS002G020082P07AtanArgument = q11EdgeS002G020082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P07AtanArgument q11EdgeS002G020082P07AtanMagnitude q11EdgeS002G020082P07AtanPositive q11EdgeS002G020082P07AtanValue
    q11EdgeS002G020082P07AtanMagnitude_exact q11EdgeS002G020082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P07AtanArgument = N3.frac (199030157468423434067) (27635850959375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27635850959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27635850959374999999 rfl
  have hInt7 : (0 : Int) * 27635850959375000000 ≤ (199030157468423434067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199030157468423434067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P07AtanPositive.lo = N3.frac (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55d4ec245da5b46f
  have hBridge10 : q11EdgeS002G020082P07AtanPositive.hi = N3.frac (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bc6852c085ecf38
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1575408764649 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1207854074397646492610718535641808464517605322551263369147326912200464606045405728773133736544918913482483301838082525481102556118762402667515817191978151962030907857043456 rfl
  have hInt13 : (2578979620887360727288585438783987497397558064630499829006162486705386714891888640790843186521919187004275363032144932420090575200010417795051210907759062931502741914266181 : Int) * 1099511627776 < ((1575408764649 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 592071217749347044190357268723416191385698400153935037130442370952493729636339453413351875135017033280965070800173619521463255906498919721243747325397848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P07AtanPositive.lo) = N3.frac (1575408764649) 1099511627776 := root129_rdn_cert (1575408764649 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1575408764651 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1285046281485344979165887484590215229769341161080097192198833085604866806046969234647663801278745879872724970196090133028011996742985899311137376341045542237953751030693887 rfl
  have hInt17 : (2578979620889067955708744639855639925427508626735754768131564022334639031846475572665938173173649524763287547459149845689316468575333662097040431473490057211074095486981563 : Int) * 1099511627776 ≤ (1575408764651 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 514879010661648557635188319775009426133962561625101214078936197548091529634775947538821810401190066890723402442166011974553815282275423077622188176330457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS002G020082P07AtanPositive.hi) = N3.frac (1575408764651) 1099511627776 := root129_rup_cert (1575408764651 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P07AtanValue.lo = N3.frac (1575408764649) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082P07AtanValue.hi = N3.frac (1575408764651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575408764649 : Int) * 1099511627776 = (1575408764649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P07AtanPositive.lo) = q11EdgeS002G020082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575408764651 : Int) * 1099511627776 = (1575408764651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P07AtanPositive.hi) = q11EdgeS002G020082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P07 : EV := ⟨⟨((-96665085157 : Rat) / 137438953472), ((-773320681253 : Rat) / 1099511627776)⟩, ⟨((540079509515 : Rat) / 2199023255552), ((540079509517 : Rat) / 2199023255552)⟩, ⟨((1575408764649 : Rat) / 1099511627776), ((1575408764651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082P07AtU_exact : edge q11EdgeS002G020082P07U q11EdgeS002G020082Y = q11EdgeS002G020082P07 := by
  refine q11Edge082_exact q11EdgeS002G020082P07U q11EdgeS002G020082Y q11EdgeS002G020082P07LogArgument q11EdgeS002G020082P07AtanArgument q11EdgeS002G020082P07LogValue q11EdgeS002G020082P07AtanValue q11EdgeS002G020082P07
    q11EdgeS002G020082P07LogArgument_exact q11EdgeS002G020082P07AtanArgument_exact q11EdgeS002G020082P07LogValue_exact q11EdgeS002G020082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P07U = N3.frac (199030157468423434067) (157182083227396930625) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (157182083227396930625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157182083227396930624 rfl
  have hInt18 : (0 : Int) * 157182083227396930625 ≤ (199030157468423434067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199030157468423434067 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P07LogValue.lo = N3.frac (540079509515) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082P07LogValue.hi = N3.frac (540079509517) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (540079509515 : Int) * (2199023255552 : Int) = (540079509515 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) = N3.frac (540079509515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (540079509517 : Int) * (2199023255552 : Int) = (540079509517 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) = N3.frac (540079509517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P07AtanValue.lo = N3.frac (1575408764649) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082P07AtanValue.hi = N3.frac (1575408764651) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((540079509515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658943746037 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1658943746037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199030157468423434067 : Int) * (-1658943746037 : Int) * (345647056373155813501519790080000 : Int) = (-330179835005000364251624662042479 : Int) * 157182083227396930625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330179835005000364251624662042479) (345647056373155813501519790080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1575408764649 : Int) * (4320588204664447668768997376 : Int) = (1088444045498321255878359375 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.lo) = N3.frac (1088444045498321255878359375) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330179835005000364251624662042479 : Int) * 4320588204664447668768997376 + (1088444045498321255878359375 : Int) * 345647056373155813501519790080000) * (345647056373155813501519790080000 : Int) = (-243104311365134663781355912042479 : Int) * 345647056373155813501519790080000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.lo)) = N3.frac (-243104311365134663781355912042479) (345647056373155813501519790080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((540079509517 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658943746035 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1658943746035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157182083227396930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69129411274631162700303958016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199030157468423434067 : Int) * (-1658943746035 : Int) * (69129411274631162700303958016000 : Int) = (-66035967000920460787337563034869 : Int) * 157182083227396930625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) - (1 : Rat))) = N3.frac (-66035967000920460787337563034869) (69129411274631162700303958016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1575408764651 : Int) * (4320588204664447668768997376 : Int) = (1088444045499703048426328125 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.hi) = N3.frac (1088444045499703048426328125) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69129411274631162700303958016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69129411274631162700303958016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66035967000920460787337563034869 : Int) * 4320588204664447668768997376 + (1088444045499703048426328125 : Int) * 69129411274631162700303958016000) * (69129411274631162700303958016000 : Int) = (-48620862272925212012516313034869 : Int) * 69129411274631162700303958016000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.hi)) = N3.frac (-48620862272925212012516313034869) (69129411274631162700303958016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345647056373155813501519790080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-773320681256 : Int) * 345647056373155813501519790080000 ≤ (-243104311365134663781355912042479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177139379951056645804544592183296 rfl
  have hInt80 : (-243104311365134663781355912042479 : Int) * 1099511627776 < ((-773320681256 : Int)+1) * 345647056373155813501519790080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168507676422099167696975197896703 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.lo))) = N3.frac (-773320681256) 1099511627776 := root129_rdn_cert (-773320681256 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69129411274631162700303958016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-773320681253 : Int)-1) * 69129411274631162700303958016000 < (-48620862272925212012516313034869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9012193985450815082953395142655 rfl
  have hInt84 : (-48620862272925212012516313034869 : Int) * 1099511627776 ≤ (-773320681253 : Int) * 69129411274631162700303958016000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60117217289180347617350562873344 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.hi))) = N3.frac (-773320681253) 1099511627776 := root129_rup_cert (-773320681253 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P07.g.lo = N3.frac (-96665085157) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-773320681256 : Int) * 137438953472 = (-96665085157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.lo))) = q11EdgeS002G020082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P07.g.hi = N3.frac (-773320681253) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-773320681253 : Int) * 1099511627776 = (-773320681253 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P07AtanValue.hi))) = q11EdgeS002G020082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P07.l.lo = N3.frac (540079509515) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (540079509515 : Int) * 2199023255552 = (540079509515 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.lo) = q11EdgeS002G020082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P07.l.hi = N3.frac (540079509517) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (540079509517 : Int) * 2199023255552 = (540079509517 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P07LogValue.hi) = q11EdgeS002G020082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P07.a.lo = N3.frac (1575408764649) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1575408764649 : Int) * 1099511627776 = (1575408764649 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082P07AtanValue.lo = q11EdgeS002G020082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P07.a.hi = N3.frac (1575408764651) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1575408764651 : Int) * 1099511627776 = (1575408764651 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082P07AtanValue.hi = q11EdgeS002G020082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P07_exact : edge (q11EdgeS002G020082X - pinnedEdge 7) q11EdgeS002G020082Y = q11EdgeS002G020082P07 := by
  rw [q11EdgeS002G020082P07U_exact]
  exact q11EdgeS002G020082P07AtU_exact

end Li2Lean.P0.Q11Data
end
