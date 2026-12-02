/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082P03U : Rat := ((34714835180943423831 : Rat) / 19632041497751001250)
def q11EdgeS002G013082P03LogArgument : Rat := ((1215443232682177114073648553934898716561 : Rat) / 385417053369417376418161745377501562500)
def q11EdgeS002G013082P03AtanArgument : Rat := ((34714835180943423831 : Rat) / 3213012767187500000)
theorem q11EdgeS002G013082P03U_exact : q11EdgeS002G013082X - pinnedEdge 3 = q11EdgeS002G013082P03U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (20 : Int) * 78528165991004005000) * (19632041497751001250 : Int) = (34714835180943423831 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 3) = N3.frac (34714835180943423831) (19632041497751001250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P03U = N3.frac (34714835180943423831) (19632041497751001250) := rfl
  have hInt9 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34714835180943423831 : Int) * 19632041497751001250 = (34714835180943423831 : Int) * 19632041497751001250 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 3) = q11EdgeS002G013082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P03LogArgument_exact : q11EdgeS002G013082P03U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P03LogArgument := by
  have hBridge1 : q11EdgeS002G013082P03U = N3.frac (34714835180943423831) (19632041497751001250) := rfl
  have hInt2 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34714835180943423831 : Int) * (34714835180943423831 : Int) * (385417053369417376418161745377501562500 : Int) = (1205119781640067237996988397684898716561 : Int) * 19632041497751001250 * 19632041497751001250 := rfl
  have hBridge6 : (q11EdgeS002G013082P03U * q11EdgeS002G013082P03U) = N3.frac (1205119781640067237996988397684898716561) (385417053369417376418161745377501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03U ^ 2) = (q11EdgeS002G013082P03U * q11EdgeS002G013082P03U) := pow_two q11EdgeS002G013082P03U
  have hBridge8 : (q11EdgeS002G013082P03U ^ 2) = N3.frac (1205119781640067237996988397684898716561) (385417053369417376418161745377501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1205119781640067237996988397684898716561 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 385417053369417376418161745377501562500) * (385417053369417376418161745377501562500 : Int) = (1215443232682177114073648553934898716561 : Int) * 385417053369417376418161745377501562500 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P03U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (1215443232682177114073648553934898716561) (385417053369417376418161745377501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P03LogArgument = N3.frac (1215443232682177114073648553934898716561) (385417053369417376418161745377501562500) := rfl
  have hInt23 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1215443232682177114073648553934898716561 : Int) * 385417053369417376418161745377501562500 = (1215443232682177114073648553934898716561 : Int) * 385417053369417376418161745377501562500 := rfl
  have hBridge26 : ((q11EdgeS002G013082P03U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P03AtanArgument_exact : q11EdgeS002G013082P03U / q11EdgeS002G013082Y = q11EdgeS002G013082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P03U = N3.frac (34714835180943423831) (19632041497751001250) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3213012767187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34714835180943423831 : Int) * 15705633198200801 * (3213012767187500000 : Int) = (34714835180943423831 : Int) * 19632041497751001250 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P03U / q11EdgeS002G013082Y) = N3.frac (34714835180943423831) (3213012767187500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P03AtanArgument = N3.frac (34714835180943423831) (3213012767187500000) := rfl
  have hInt10 : (3213012767187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3213012767187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34714835180943423831 : Int) * 3213012767187500000 = (34714835180943423831 : Int) * 3213012767187500000 := rfl
  have hBridge13 : (q11EdgeS002G013082P03U / q11EdgeS002G013082Y) = q11EdgeS002G013082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P03LogK : Int := 2
def q11EdgeS002G013082P03LogDown : Rat := ((866849271167 : Rat) / 1099511627776)
def q11EdgeS002G013082P03LogUp : Rat := ((6772259931 : Rat) / 8589934592)
def q11EdgeS002G013082P03LogY : Rat := ((-232662356609 : Rat) / 1966360898943)
theorem q11EdgeS002G013082P03LogK_exact : logRed q11EdgeS002G013082P03LogArgument = q11EdgeS002G013082P03LogK := by
  have hBridge1 : q11EdgeS002G013082P03LogArgument = N3.frac (1215443232682177114073648553934898716561) (385417053369417376418161745377501562500) := rfl
  have hInt2 : (385417053369417376418161745377501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-141024418920429942287369024255989663959 : Int) * 1215443232682177114073648553934898716561 + (444731685122093802809896706555285219698 : Int) * 385417053369417376418161745377501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P03LogArgument.num = (1215443232682177114073648553934898716561 : Int) ∧ q11EdgeS002G013082P03LogArgument.den = (385417053369417376418161745377501562500 : Nat) := N3.canonical hInt2 (-141024418920429942287369024255989663959) (444731685122093802809896706555285219698) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1215443232682177114073648553934898716561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1215443232682177114073648553934898716561 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1215443232682177114073648553934898716561 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 385417053369417376418161745377501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (385417053369417376418161745377501562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 385417053369417376418161745377501562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (770834106738834752836323490755003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1215443232682177114073648553934898716561 : Int) * 1 * (770834106738834752836323490755003125000 : Int) = (1215443232682177114073648553934898716561 : Int) * 385417053369417376418161745377501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P03LogArgument / pow2z (1 : Int)) = N3.frac (1215443232682177114073648553934898716561) (770834106738834752836323490755003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (770834106738834752836323490755003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770834106738834752836323490755003124999 rfl
  have hInt41 : (4 : Int) * 770834106738834752836323490755003125000 < (1215443232682177114073648553934898716561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562993271091192330875651698784683649682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1215443232682177114073648553934898716561 : Int) - (Nat.log2 385417053369417376418161745377501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G013082P03LogDown_exact : rdn (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK) = q11EdgeS002G013082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogArgument = N3.frac (1215443232682177114073648553934898716561) (385417053369417376418161745377501562500) := rfl
  have hInt10 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215443232682177114073648553934898716561 : Int) * 1 * (1541668213477669505672646981510006250000 : Int) = (1215443232682177114073648553934898716561 : Int) * 385417053369417376418161745377501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK) = N3.frac (1215443232682177114073648553934898716561) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1541668213477669505672646981510006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866849271167 : Int) * 1541668213477669505672646981510006250000 ≤ (1215443232682177114073648553934898716561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1255303736616151874677574849563565048336 rfl
  have hInt18 : (1215443232682177114073648553934898716561 : Int) * 1099511627776 < ((866849271167 : Int)+1) * 1541668213477669505672646981510006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286364476861517630995072131946441201663 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK)) = N3.frac (866849271167) 1099511627776 := root129_rdn_cert (866849271167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P03LogDown = N3.frac (866849271167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866849271167 : Int) * 1099511627776 = (866849271167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK)) = q11EdgeS002G013082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P03LogUp_exact : rup (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK) = q11EdgeS002G013082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogArgument = N3.frac (1215443232682177114073648553934898716561) (385417053369417376418161745377501562500) := rfl
  have hInt10 : (385417053369417376418161745377501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215443232682177114073648553934898716561 : Int) * 1 * (1541668213477669505672646981510006250000 : Int) = (1215443232682177114073648553934898716561 : Int) * 385417053369417376418161745377501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK) = N3.frac (1215443232682177114073648553934898716561) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1541668213477669505672646981510006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866849271168 : Int)-1) * 1541668213477669505672646981510006250000 < (1215443232682177114073648553934898716561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255303736616151874677574849563565048335 rfl
  have hInt18 : (1215443232682177114073648553934898716561 : Int) * 1099511627776 ≤ (866849271168 : Int) * 1541668213477669505672646981510006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286364476861517630995072131946441201664 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK)) = N3.frac (866849271168) 1099511627776 := root129_rup_cert (866849271168 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P03LogUp = N3.frac (6772259931) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866849271168 : Int) * 8589934592 = (6772259931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P03LogArgument / pow2z q11EdgeS002G013082P03LogK)) = q11EdgeS002G013082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P03LogY_exact : logCoordinate q11EdgeS002G013082P03LogDown = q11EdgeS002G013082P03LogY := by
  have hBridge1 : q11EdgeS002G013082P03LogDown = N3.frac (866849271167) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((866849271167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-232662356609 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P03LogDown - (1 : Rat)) = N3.frac (-232662356609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((866849271167 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1966360898943 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P03LogDown + (1 : Rat)) = N3.frac (1966360898943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-232662356609 : Int) * 1099511627776 * (1966360898943 : Int) = (-232662356609 : Int) * 1099511627776 * (1966360898943 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P03LogDown - (1 : Rat)) / (q11EdgeS002G013082P03LogDown + (1 : Rat))) = N3.frac (-232662356609) (1966360898943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P03LogDown = ((q11EdgeS002G013082P03LogDown - (1 : Rat)) / (q11EdgeS002G013082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P03LogDown = N3.frac (-232662356609) (1966360898943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt23 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-232662356609 : Int) * 1966360898943 = (-232662356609 : Int) * 1966360898943 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P03LogDown = q11EdgeS002G013082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P03LogH0 : Rat := ((47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084 : Rat) / 47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695)
def q11EdgeS002G013082P03LogH1 : Rat := ((4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669 : Rat) / 12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055)
def q11EdgeS002G013082P03LogH2 : Rat := ((642304211564278795183642217903830971221004877455585988832529108507276181664 : Rat) / 3179377288862781196722463641847768455684112785654208768483950489837979408695)
def q11EdgeS002G013082P03LogH3 : Rat := ((23752238408181641921724219247927658685725033807185 : Rat) / 164454440264642098834954640191136355823146735808011)
def q11EdgeS002G013082P03LogH4 : Rat := ((4779945887050759446388852 : Rat) / 42532327033811153643689739)
def q11EdgeS002G013082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P03LogP1 : Rat := ((54131772182853485978881 : Rat) / 3866575184891923058517249)
def q11EdgeS002G013082P03LogP2 : Rat := ((2930248759656350458263363548892830458778012161 : Rat) / 14950403660422008984995876381012395983922430528001)
def q11EdgeS002G013082P03LogP3 : Rat := ((158619558296806561847263831357748616501548267917950429330310407171841 : Rat) / 57806859797505112667681157124504881012438414284621977608799099815235989249)
def q11EdgeS002G013082P03LogP4 : Rat := ((8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921 : Rat) / 223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001)
def q11EdgeS002G013082P03LogP5 : Rat := ((464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401 : Rat) / 864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249)
def q11EdgeS002G013082P03LogP6 : Rat := ((25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281 : Rat) / 3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001)
theorem q11EdgeS002G013082P03LogH6_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 6 0 = q11EdgeS002G013082P03LogH6 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P03LogH5_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 5 1 = q11EdgeS002G013082P03LogH5 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54131772182853485978881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3866575184891923058517249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH6)) = q11EdgeS002G013082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 5 0 q11EdgeS002G013082P03LogH6 q11EdgeS002G013082P03LogH5 q11EdgeS002G013082P03LogH6_exact hBridge32
theorem q11EdgeS002G013082P03LogH4_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 4 2 = q11EdgeS002G013082P03LogH4 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH4 = N3.frac (4779945887050759446388852) (42532327033811153643689739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42532327033811153643689739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54131772182853485978881 : Int) * (1 : Int) * (42532327033811153643689739 : Int) = (54131772182853485978881 : Int) * 3866575184891923058517249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH5) = N3.frac (54131772182853485978881) (42532327033811153643689739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42532327033811153643689739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42532327033811153643689739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42532327033811153643689739 + (54131772182853485978881 : Int) * 9) * (42532327033811153643689739 : Int) = (4779945887050759446388852 : Int) * 9 * 42532327033811153643689739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH5)) = N3.frac (4779945887050759446388852) (42532327033811153643689739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42532327033811153643689739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42532327033811153643689739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4779945887050759446388852 : Int) * 42532327033811153643689739 = (4779945887050759446388852 : Int) * 42532327033811153643689739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH5)) = q11EdgeS002G013082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 4 1 q11EdgeS002G013082P03LogH5 q11EdgeS002G013082P03LogH4 q11EdgeS002G013082P03LogH5_exact hBridge32
theorem q11EdgeS002G013082P03LogH3_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 3 3 = q11EdgeS002G013082P03LogH3 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH3 = N3.frac (23752238408181641921724219247927658685725033807185) (164454440264642098834954640191136355823146735808011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P03LogH4 = N3.frac (4779945887050759446388852) (42532327033811153643689739) := rfl
  have hInt19 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42532327033811153643689739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164454440264642098834954640191136355823146735808011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54131772182853485978881 : Int) * (4779945887050759446388852 : Int) * (164454440264642098834954640191136355823146735808011 : Int) = (258746941804199231016413506336750710989785834612 : Int) * 3866575184891923058517249 * 42532327033811153643689739 := rfl
  have hBridge23 : ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH4) = N3.frac (258746941804199231016413506336750710989785834612) (164454440264642098834954640191136355823146735808011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164454440264642098834954640191136355823146735808011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164454440264642098834954640191136355823146735808011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164454440264642098834954640191136355823146735808011 + (258746941804199231016413506336750710989785834612 : Int) * 7) * (164454440264642098834954640191136355823146735808011 : Int) = (23752238408181641921724219247927658685725033807185 : Int) * 7 * 164454440264642098834954640191136355823146735808011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH4)) = N3.frac (23752238408181641921724219247927658685725033807185) (164454440264642098834954640191136355823146735808011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164454440264642098834954640191136355823146735808011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164454440264642098834954640191136355823146735808011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23752238408181641921724219247927658685725033807185 : Int) * 164454440264642098834954640191136355823146735808011 = (23752238408181641921724219247927658685725033807185 : Int) * 164454440264642098834954640191136355823146735808011 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH4)) = q11EdgeS002G013082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 3 2 q11EdgeS002G013082P03LogH4 q11EdgeS002G013082P03LogH3 q11EdgeS002G013082P03LogH4_exact hBridge32
theorem q11EdgeS002G013082P03LogH2_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 2 4 = q11EdgeS002G013082P03LogH2 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH2 = N3.frac (642304211564278795183642217903830971221004877455585988832529108507276181664) (3179377288862781196722463641847768455684112785654208768483950489837979408695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P03LogH3 = N3.frac (23752238408181641921724219247927658685725033807185) (164454440264642098834954640191136355823146735808011) := rfl
  have hInt19 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164454440264642098834954640191136355823146735808011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (635875457772556239344492728369553691136822557130841753696790097967595881739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54131772182853485978881 : Int) * (23752238408181641921724219247927658685725033807185 : Int) * (635875457772556239344492728369553691136822557130841753696790097967595881739 : Int) = (1285750758344511167829897906855456016836464064948847027147802107936059985 : Int) * 3866575184891923058517249 * 164454440264642098834954640191136355823146735808011 := rfl
  have hBridge23 : ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH3) = N3.frac (1285750758344511167829897906855456016836464064948847027147802107936059985) (635875457772556239344492728369553691136822557130841753696790097967595881739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (635875457772556239344492728369553691136822557130841753696790097967595881739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3179377288862781196722463641847768455684112785654208768483950489837979408695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 635875457772556239344492728369553691136822557130841753696790097967595881739 + (1285750758344511167829897906855456016836464064948847027147802107936059985 : Int) * 5) * (3179377288862781196722463641847768455684112785654208768483950489837979408695 : Int) = (642304211564278795183642217903830971221004877455585988832529108507276181664 : Int) * 5 * 635875457772556239344492728369553691136822557130841753696790097967595881739 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH3)) = N3.frac (642304211564278795183642217903830971221004877455585988832529108507276181664) (3179377288862781196722463641847768455684112785654208768483950489837979408695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3179377288862781196722463641847768455684112785654208768483950489837979408695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3179377288862781196722463641847768455684112785654208768483950489837979408695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (642304211564278795183642217903830971221004877455585988832529108507276181664 : Int) * 3179377288862781196722463641847768455684112785654208768483950489837979408695 = (642304211564278795183642217903830971221004877455585988832529108507276181664 : Int) * 3179377288862781196722463641847768455684112785654208768483950489837979408695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH3)) = q11EdgeS002G013082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 2 3 q11EdgeS002G013082P03LogH3 q11EdgeS002G013082P03LogH2 q11EdgeS002G013082P03LogH3_exact hBridge32
theorem q11EdgeS002G013082P03LogH1_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 1 5 = q11EdgeS002G013082P03LogH1 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH1 = N3.frac (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669) (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P03LogH2 = N3.frac (642304211564278795183642217903830971221004877455585988832529108507276181664) (3179377288862781196722463641847768455684112785654208768483950489837979408695) := rfl
  have hInt19 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3179377288862781196722463641847768455684112785654208768483950489837979408695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54131772182853485978881 : Int) * (642304211564278795183642217903830971221004877455585988832529108507276181664 : Int) * (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) = (34769065252484867228760686800327481905677763479929132858417318108879631795739752547466515023437984 : Int) * 3866575184891923058517249 * 3179377288862781196722463641847768455684112785654208768483950489837979408695 := rfl
  have hBridge23 : ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH2) = N3.frac (34769065252484867228760686800327481905677763479929132858417318108879631795739752547466515023437984) (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 + (34769065252484867228760686800327481905677763479929132858417318108879631795739752547466515023437984 : Int) * 3) * (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) = (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669 : Int) * 3 * 12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH2)) = N3.frac (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669) (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669 : Int) * 12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 = (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669 : Int) * 12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH2)) = q11EdgeS002G013082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 1 4 q11EdgeS002G013082P03LogH2 q11EdgeS002G013082P03LogH1 q11EdgeS002G013082P03LogH2_exact hBridge32
theorem q11EdgeS002G013082P03LogH0_exact : hsum (q11EdgeS002G013082P03LogY ^ 2) 0 6 = q11EdgeS002G013082P03LogH0 := by
  have hBridge1 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt2 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge6 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge8 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P03LogH0 = N3.frac (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084) (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P03LogH1 = N3.frac (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669) (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055) := rfl
  have hInt19 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54131772182853485978881 : Int) * (4132536174761081291272650994654803974065801179419763323894082763414095744618914502728293581849464669 : Int) * (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) = (223701506749567652421530633242033402472435019390152254454516166259075918859342841309973336450956696673845577805407289655389 : Int) * 3866575184891923058517249 * 12293301328525789272131670923563429476480370247819502573106996335915648338469524250542481200478080055 := rfl
  have hBridge23 : ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH1) = N3.frac (223701506749567652421530633242033402472435019390152254454516166259075918859342841309973336450956696673845577805407289655389) (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 + (223701506749567652421530633242033402472435019390152254454516166259075918859342841309973336450956696673845577805407289655389 : Int) * 1) * (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) = (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084 : Int) * 1 * 47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH1)) = N3.frac (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084) (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084 : Int) * 47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 = (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084 : Int) * 47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P03LogY ^ 2) * q11EdgeS002G013082P03LogH1)) = q11EdgeS002G013082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 0 5 q11EdgeS002G013082P03LogH1 q11EdgeS002G013082P03LogH0 q11EdgeS002G013082P03LogH1_exact hBridge32
theorem q11EdgeS002G013082P03LogP0_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P03LogP0 := by
  have hBridge1 : q11EdgeS002G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P03LogP1_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P03LogP1 := by
  have hBridge1 : q11EdgeS002G013082P03LogP1 = N3.frac (54131772182853485978881) (3866575184891923058517249) := rfl
  have hBridge2 : q11EdgeS002G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt4 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge8 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge10 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54131772182853485978881 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1 * 3866575184891923058517249 := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogP0 * (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54131772182853485978881 : Int) * 3866575184891923058517249 = (54131772182853485978881 : Int) * 3866575184891923058517249 := rfl
  have hBridge19 : (q11EdgeS002G013082P03LogP0 * (q11EdgeS002G013082P03LogY ^ 2)) = q11EdgeS002G013082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 0 q11EdgeS002G013082P03LogP0 q11EdgeS002G013082P03LogP1 q11EdgeS002G013082P03LogP0_exact hBridge19
theorem q11EdgeS002G013082P03LogP2_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P03LogP2 := by
  have hBridge1 : q11EdgeS002G013082P03LogP2 = N3.frac (2930248759656350458263363548892830458778012161) (14950403660422008984995876381012395983922430528001) := rfl
  have hBridge2 : q11EdgeS002G013082P03LogP1 = N3.frac (54131772182853485978881) (3866575184891923058517249) := rfl
  have hBridge3 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt4 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge8 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge10 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge9.trans hBridge8
  have hInt11 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14950403660422008984995876381012395983922430528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54131772182853485978881 : Int) * (54131772182853485978881 : Int) * (14950403660422008984995876381012395983922430528001 : Int) = (2930248759656350458263363548892830458778012161 : Int) * 3866575184891923058517249 * 3866575184891923058517249 := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogP1 * (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (2930248759656350458263363548892830458778012161) (14950403660422008984995876381012395983922430528001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14950403660422008984995876381012395983922430528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14950403660422008984995876381012395983922430528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2930248759656350458263363548892830458778012161 : Int) * 14950403660422008984995876381012395983922430528001 = (2930248759656350458263363548892830458778012161 : Int) * 14950403660422008984995876381012395983922430528001 := rfl
  have hBridge19 : (q11EdgeS002G013082P03LogP1 * (q11EdgeS002G013082P03LogY ^ 2)) = q11EdgeS002G013082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 1 q11EdgeS002G013082P03LogP1 q11EdgeS002G013082P03LogP2 q11EdgeS002G013082P03LogP1_exact hBridge19
theorem q11EdgeS002G013082P03LogP3_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P03LogP3 := by
  have hBridge1 : q11EdgeS002G013082P03LogP3 = N3.frac (158619558296806561847263831357748616501548267917950429330310407171841) (57806859797505112667681157124504881012438414284621977608799099815235989249) := rfl
  have hBridge2 : q11EdgeS002G013082P03LogP2 = N3.frac (2930248759656350458263363548892830458778012161) (14950403660422008984995876381012395983922430528001) := rfl
  have hBridge3 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt4 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge8 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge10 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge9.trans hBridge8
  have hInt11 : (14950403660422008984995876381012395983922430528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57806859797505112667681157124504881012438414284621977608799099815235989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2930248759656350458263363548892830458778012161 : Int) * (54131772182853485978881 : Int) * (57806859797505112667681157124504881012438414284621977608799099815235989249 : Int) = (158619558296806561847263831357748616501548267917950429330310407171841 : Int) * 14950403660422008984995876381012395983922430528001 * 3866575184891923058517249 := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogP2 * (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (158619558296806561847263831357748616501548267917950429330310407171841) (57806859797505112667681157124504881012438414284621977608799099815235989249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57806859797505112667681157124504881012438414284621977608799099815235989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57806859797505112667681157124504881012438414284621977608799099815235989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158619558296806561847263831357748616501548267917950429330310407171841 : Int) * 57806859797505112667681157124504881012438414284621977608799099815235989249 = (158619558296806561847263831357748616501548267917950429330310407171841 : Int) * 57806859797505112667681157124504881012438414284621977608799099815235989249 := rfl
  have hBridge19 : (q11EdgeS002G013082P03LogP2 * (q11EdgeS002G013082P03LogY ^ 2)) = q11EdgeS002G013082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 2 q11EdgeS002G013082P03LogP2 q11EdgeS002G013082P03LogP3 q11EdgeS002G013082P03LogP2_exact hBridge19
theorem q11EdgeS002G013082P03LogP4_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P03LogP4 := by
  have hBridge1 : q11EdgeS002G013082P03LogP4 = N3.frac (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921) (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001) := rfl
  have hBridge2 : q11EdgeS002G013082P03LogP3 = N3.frac (158619558296806561847263831357748616501548267917950429330310407171841) (57806859797505112667681157124504881012438414284621977608799099815235989249) := rfl
  have hBridge3 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt4 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge8 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge10 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge9.trans hBridge8
  have hInt11 : (57806859797505112667681157124504881012438414284621977608799099815235989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158619558296806561847263831357748616501548267917950429330310407171841 : Int) * (54131772182853485978881 : Int) * (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 : Int) = (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921 : Int) * 57806859797505112667681157124504881012438414284621977608799099815235989249 * 3866575184891923058517249 := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogP3 * (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921) (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921 : Int) * 223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 = (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921 : Int) * 223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 := rfl
  have hBridge19 : (q11EdgeS002G013082P03LogP3 * (q11EdgeS002G013082P03LogY ^ 2)) = q11EdgeS002G013082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 3 q11EdgeS002G013082P03LogP3 q11EdgeS002G013082P03LogP4 q11EdgeS002G013082P03LogP3_exact hBridge19
theorem q11EdgeS002G013082P03LogP5_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P03LogP5 := by
  have hBridge1 : q11EdgeS002G013082P03LogP5 = N3.frac (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401) (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249) := rfl
  have hBridge2 : q11EdgeS002G013082P03LogP4 = N3.frac (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921) (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001) := rfl
  have hBridge3 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt4 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge8 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge10 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge9.trans hBridge8
  have hInt11 : (223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8586357793467580313021400592680631887605331270470339501973475758337970128675702398663889921 : Int) * (54131772182853485978881 : Int) * (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 : Int) = (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401 : Int) * 223514569609559804947848562246607808663279459051263683147399933380284515244900440918954203645056001 * 3866575184891923058517249 := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogP4 * (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401) (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401 : Int) * 864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 = (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401 : Int) * 864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 := rfl
  have hBridge19 : (q11EdgeS002G013082P03LogP4 * (q11EdgeS002G013082P03LogY ^ 2)) = q11EdgeS002G013082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 4 q11EdgeS002G013082P03LogP4 q11EdgeS002G013082P03LogP5 q11EdgeS002G013082P03LogP4_exact hBridge19
theorem q11EdgeS002G013082P03LogP6_exact : (q11EdgeS002G013082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P03LogP6 := by
  have hBridge1 : q11EdgeS002G013082P03LogP6 = N3.frac (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281) (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001) := rfl
  have hBridge2 : q11EdgeS002G013082P03LogP5 = N3.frac (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401) (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249) := rfl
  have hBridge3 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hInt4 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge8 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge10 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge9.trans hBridge8
  have hInt11 : (864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464794763956455601293642885984345296499202084532143500839395186236168919954697353836207949783421867417731914758401 : Int) * (54131772182853485978881 : Int) * (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 : Int) = (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281 : Int) * 864235888314122309524556799851756860867424076227687090947037116483440443679250837296184484442347349398820421874372629461249 * 3866575184891923058517249 := rfl
  have hBridge15 : (q11EdgeS002G013082P03LogP5 * (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281) (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281 : Int) * 3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 = (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281 : Int) * 3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 := rfl
  have hBridge19 : (q11EdgeS002G013082P03LogP5 * (q11EdgeS002G013082P03LogY ^ 2)) = q11EdgeS002G013082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03LogY ^ 2) 5 q11EdgeS002G013082P03LogP5 q11EdgeS002G013082P03LogP6 q11EdgeS002G013082P03LogP5_exact hBridge19
def q11EdgeS002G013082P03LogPositive : QI := ⟨((1262830980847 : Rat) / 1099511627776), ((1262830980853 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P03LogPositive_exact : logPos q11EdgeS002G013082P03LogArgument q11EdgeS002G013082P03LogK = q11EdgeS002G013082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P03LogArgument q11EdgeS002G013082P03LogK q11EdgeS002G013082P03LogDown q11EdgeS002G013082P03LogUp q11EdgeS002G013082P03LogY q11EdgeS002G013082P03LogH0 q11EdgeS002G013082P03LogP6 q11EdgeS002G013082P03LogPositive
    q11EdgeS002G013082P03LogDown_exact q11EdgeS002G013082P03LogUp_exact q11EdgeS002G013082P03LogY_exact q11EdgeS002G013082P03LogH0_exact q11EdgeS002G013082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03LogDown = N3.frac (866849271167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P03LogUp = N3.frac (6772259931) (8589934592) := rfl
  have hBridge6 : q11EdgeS002G013082P03LogY = N3.frac (-232662356609) (1966360898943) := rfl
  have hBridge7 : q11EdgeS002G013082P03LogH0 = N3.frac (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084) (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695) := rfl
  have hBridge8 : q11EdgeS002G013082P03LogP6 = N3.frac (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281) (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (866849271167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866849271166 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1966360898943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1966360898942 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-232662356609 : Int) * 1 < (0 : Int) * 1966360898943 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232662356608 rfl
  have hBridge16 : q11EdgeS002G013082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082P03LogY) = N3.frac (232662356609) (1966360898943) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-232662356609) (1966360898943))
  have hInt18 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-232662356609 : Int) * (47756675364026294676272154625088660750180759211912942256541557572848300321218138892600119980780060913608968780895901910024084 : Int) * (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) = (-11111180634005330662023750250119166685700777260972450772353897031042335745194783880309421466204436758278832235681550316696707663386571156 : Int) * 1966360898943 * 47532973857276727023850623991846627347708324192522790002087041406589224402358796051290146644329104216935123203090494620368695 := rfl
  have hBridge22 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0) = N3.frac (-11111180634005330662023750250119166685700777260972450772353897031042335745194783880309421466204436758278832235681550316696707663386571156) (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11111180634005330662023750250119166685700777260972450772353897031042335745194783880309421466204436758278832235681550316696707663386571156 : Int) * (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) = (-22222361268010661324047500500238333371401554521944901544707794062084671490389567760618842932408873516557664471363100633393415326773142312 : Int) * 1 * 93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) = N3.frac (-22222361268010661324047500500238333371401554521944901544707794062084671490389567760618842932408873516557664471363100633393415326773142312) (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6570856547780682623943661975469272729816081577365033300446453966552307350339617408371929387781071067029233317933090236397450912228289576282281151398436692610943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232662356609 : Int) * (25160164274274015391519440034298900656984840205298027717122418196726831469149446847314655885666485130015650541311210425605390328103329281 : Int) * (6570856547780682623943661975469272729816081577365033300446453966552307350339617408371929387781071067029233317933090236397450912228289576282281151398436692610943 : Int) = (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * 1966360898943 * 3341633039648412835533921744797014634529463053329974038751602783351088547550817351551865849433536473330242363059170071043923664939491468795643584001 := rfl
  have hBridge32 : ((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) = N3.frac (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129) (6570856547780682623943661975469272729816081577365033300446453966552307350339617408371929387781071067029233317933090236397450912228289576282281151398436692610943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1966360898943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-232662356609 : Int) * (-232662356609 : Int) * (3866575184891923058517249 : Int) = (54131772182853485978881 : Int) * 1966360898943 * 1966360898943 := rfl
  have hBridge37 : (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) = N3.frac (54131772182853485978881) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082P03LogY ^ 2) = (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogY) := pow_two q11EdgeS002G013082P03LogY
  have hBridge39 : (q11EdgeS002G013082P03LogY ^ 2) = N3.frac (54131772182853485978881) (3866575184891923058517249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3866575184891923058517249 - (54131772182853485978881 : Int) * 1) * (3866575184891923058517249 : Int) = (3812443412709069572538368 : Int) * 1 * 3866575184891923058517249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2)) = N3.frac (3812443412709069572538368) (3866575184891923058517249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6570856547780682623943661975469272729816081577365033300446453966552307350339617408371929387781071067029233317933090236397450912228289576282281151398436692610943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3866575184891923058517249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6478865032632990699512077383109057202638209179423916155064676043576204783871668101773520142939261221211184768496447389156392340202416632440769674548195650174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3812443412709069572538368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * 3866575184891923058517249 * (6478865032632990699512077383109057202638209179423916155064676043576204783871668101773520142939261221211184768496447389156392340202416632440769674548195650174976 : Int) = (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * 6570856547780682623943661975469272729816081577365033300446453966552307350339617408371929387781071067029233317933090236397450912228289576282281151398436692610943 * (3812443412709069572538368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))) = N3.frac (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129) (6478865032632990699512077383109057202638209179423916155064676043576204783871668101773520142939261221211184768496447389156392340202416632440769674548195650174976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6478865032632990699512077383109057202638209179423916155064676043576204783871668101773520142939261221211184768496447389156392340202416632440769674548195650174976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * (3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 : Int) = (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * 1 * 6478865032632990699512077383109057202638209179423916155064676043576204783871668101773520142939261221211184768496447389156392340202416632440769674548195650174976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2)))) = N3.frac (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129) (3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G013082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G013082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((6772259931 : Int) * 1099511627776 - (866849271167 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G013082P03LogUp - q11EdgeS002G013082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866849271167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (866849271167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (866849271167 : Int) = (1 : Int) * 1099511627776 * (866849271167 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082P03LogUp - q11EdgeS002G013082P03LogDown) / q11EdgeS002G013082P03LogDown) = N3.frac (1) (866849271167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16197162581582476748780193457772643006595522948559790387661690108940511959679170254433800357348153053027961921241118472890980850506041581101924186370489125437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22222361268010661324047500500238333371401554521944901544707794062084671490389567760618842932408873516557664471363100633393415326773142312 : Int) * 3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 - (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * 93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385) * (16197162581582476748780193457772643006595522948559790387661690108940511959679170254433800357348153053027961921241118472890980850506041581101924186370489125437440 : Int) = (-3850977037805106039005865157123293739682543457112168433057064242834043509607507991061280102055617037022550325073773491764737008885553713632279396418386938032773 : Int) * 93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 * 3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) = N3.frac (-3850977037805106039005865157123293739682543457112168433057064242834043509607507991061280102055617037022550325073773491764737008885553713632279396418386938032773) (16197162581582476748780193457772643006595522948559790387661690108940511959679170254433800357348153053027961921241118472890980850506041581101924186370489125437440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16197162581582476748780193457772643006595522948559790387661690108940511959679170254433800357348153053027961921241118472890980850506041581101924186370489125437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1544681795271156000974673600938095379504730505805949248090905199903536983459393525546436343893828683188244049190627906121347508478740842924301546704338944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3850977037805106039005865157123293739682543457112168433057064242834043509607507991061280102055617037022550325073773491764737008885553713632279396418386938032773 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16197162581582476748780193457772643006595522948559790387661690108940511959679170254433800357348153053027961921241118472890980850506041581101924186370489125437440) * (1544681795271156000974673600938095379504730505805949248090905199903536983459393525546436343893828683188244049190627906121347508478740842924301546704338944000000000000000000000 : Int) = (1774125873106457879972702294378060019371177313962827839139654383616042012209320064235491405395472146156685606992720026090654981133572051416898273144777363176830446235637868171 : Int) * 16197162581582476748780193457772643006595522948559790387661690108940511959679170254433800357348153053027961921241118472890980850506041581101924186370489125437440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogK : Rat) * L2.lo)) = N3.frac (1774125873106457879972702294378060019371177313962827839139654383616042012209320064235491405395472146156685606992720026090654981133572051416898273144777363176830446235637868171) (1544681795271156000974673600938095379504730505805949248090905199903536983459393525546436343893828683188244049190627906121347508478740842924301546704338944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22222361268010661324047500500238333371401554521944901544707794062084671490389567760618842932408873516557664471363100633393415326773142312 : Int) * 3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 + (5853823112722162653604050711616042015952071278551930495845502237795288779833891984305013241703056494959297015993672726491639989229816311776173568129 : Int) * 93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385) * (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 : Int) = (-1283659012582189269292881176862417744188794345650882573423848312625196162409851701087647060737522301535173253374726840534933427206879104579993744433541734117161 : Int) * 93466981203428783132531733993959017254022468190173187947518287586392050459359394133038091490461272261150480945939482557486692618295789385 * 3239432516316495349756038691554528601319104589711958077532338021788102391935834050886760071469630610605592384248223694578196170101208316220384837274097825087488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) = N3.frac (-1283659012582189269292881176862417744188794345650882573423848312625196162409851701087647060737522301535173253374726840534933427206879104579993744433541734117161) (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866849271167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1283659012582189269292881176862417744188794345650882573423848312625196162409851701087647060737522301535173253374726840534933427206879104579993744433541734117161 : Int) * 866849271167 + (1 : Int) * 5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480) * (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 : Int) = (-1283659012575960903677954463120930419389783817601694481685457130648982403813267336382951510678285098124573890499518023476063415526614295313557322201678206119721 : Int) * 5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 * 866849271167 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogUp - q11EdgeS002G013082P03LogDown) / q11EdgeS002G013082P03LogDown)) = N3.frac (-1283659012575960903677954463120930419389783817601694481685457130648982403813267336382951510678285098124573890499518023476063415526614295313557322201678206119721) (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (514893931757052000324891200312698459834910168601983082696968399967845661153131175182145447964609561062748016396875968707115836159580280974767182234779648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1283659012575960903677954463120930419389783817601694481685457130648982403813267336382951510678285098124573890499518023476063415526614295313557322201678206119721 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480) * (514893931757052000324891200312698459834910168601983082696968399967845661153131175182145447964609561062748016396875968707115836159580280974767182234779648000000000000000000000 : Int) = (591375291037940823475741033656481236258578892481533429354060689491588737770304022435768539205543076020610298305190393709276487386047285032356409331161024937340274438620984103 : Int) * 5399054193860825582926731152590881002198507649519930129220563369646837319893056751477933452449384351009320640413706157630326950168680527033974728790163041812480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogUp - q11EdgeS002G013082P03LogDown) / q11EdgeS002G013082P03LogDown)) + ((q11EdgeS002G013082P03LogK : Rat) * L2.hi)) = N3.frac (591375291037940823475741033656481236258578892481533429354060689491588737770304022435768539205543076020610298305190393709276487386047285032356409331161024937340274438620984103) (514893931757052000324891200312698459834910168601983082696968399967845661153131175182145447964609561062748016396875968707115836159580280974767182234779648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1544681795271156000974673600938095379504730505805949248090905199903536983459393525546436343893828683188244049190627906121347508478740842924301546704338944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262830980847 : Int) * 1544681795271156000974673600938095379504730505805949248090905199903536983459393525546436343893828683188244049190627906121347508478740842924301546704338944000000000000000000000 ≤ (1774125873106457879972702294378060019371177313962827839139654383616042012209320064235491405395472146156685606992720026090654981133572051416898273144777363176830446235637868171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19946307970778658738258011831734689462933353950118905452079224106428804174476332741213220012922310624648901738138510628428417158105501378096137413760900902644094362709917696 rfl
  have hInt115 : (1774125873106457879972702294378060019371177313962827839139654383616042012209320064235491405395472146156685606992720026090654981133572051416898273144777363176830446235637868171 : Int) * 1099511627776 < ((1262830980847 : Int)+1) * 1544681795271156000974673600938095379504730505805949248090905199903536983459393525546436343893828683188244049190627906121347508478740842924301546704338944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1524735487300377342236415589106360690041797151855830342638825975797108179284917192805223123880906372563595147452489395492919091320635341546205409290578043097355905637290082303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogK : Rat) * L2.lo))) = N3.frac (1262830980847) 1099511627776 := root129_rdn_cert (1262830980847 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (514893931757052000324891200312698459834910168601983082696968399967845661153131175182145447964609561062748016396875968707115836159580280974767182234779648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262830980853 : Int)-1) * 514893931757052000324891200312698459834910168601983082696968399967845661153131175182145447964609561062748016396875968707115836159580280974767182234779648000000000000000000000 < (591375291037940823475741033656481236258578892481533429354060689491588737770304022435768539205543076020610298305190393709276487386047285032356409331161024937340274438620984103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131330056722920802405880146841575909935119015119534920146049390815113176464115136581522377420076549504565345890151467691486656428641048804401736896233456010722831800549244927 rfl
  have hInt119 : (591375291037940823475741033656481236258578892481533429354060689491588737770304022435768539205543076020610298305190393709276487386047285032356409331161024937340274438620984103 : Int) * 1099511627776 ≤ (1262830980853 : Int) * 514893931757052000324891200312698459834910168601983082696968399967845661153131175182145447964609561062748016396875968707115836159580280974767182234779648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383563875034131197919011053471122549899791153482448162550919009152732484689016038600623070544533011558182670506724501015629179730939232170365445338546191989277168199450755072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogUp - q11EdgeS002G013082P03LogDown) / q11EdgeS002G013082P03LogDown)) + ((q11EdgeS002G013082P03LogK : Rat) * L2.hi))) = N3.frac (1262830980853) 1099511627776 := root129_rup_cert (1262830980853 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082P03LogPositive.lo = N3.frac (1262830980847) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082P03LogPositive.hi = N3.frac (1262830980853) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262830980847 : Int) * 1099511627776 = (1262830980847 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogK : Rat) * L2.lo))) = q11EdgeS002G013082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262830980853 : Int) * 1099511627776 = (1262830980853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082P03LogY * q11EdgeS002G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P03LogY) * q11EdgeS002G013082P03LogP6) / ((1 : Rat) - (q11EdgeS002G013082P03LogY ^ 2))))) + ((q11EdgeS002G013082P03LogUp - q11EdgeS002G013082P03LogDown) / q11EdgeS002G013082P03LogDown)) + ((q11EdgeS002G013082P03LogK : Rat) * L2.hi))) = q11EdgeS002G013082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082P03LogValue : QI := ⟨((1262830980847 : Rat) / 1099511627776), ((1262830980853 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P03LogValue_exact : logI q11EdgeS002G013082P03LogArgument = q11EdgeS002G013082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P03LogArgument q11EdgeS002G013082P03LogK q11EdgeS002G013082P03LogPositive q11EdgeS002G013082P03LogValue q11EdgeS002G013082P03LogK_exact q11EdgeS002G013082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03LogArgument = N3.frac (1215443232682177114073648553934898716561) (385417053369417376418161745377501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (385417053369417376418161745377501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385417053369417376418161745377501562499 rfl
  have hInt7 : (0 : Int) * 385417053369417376418161745377501562500 < (1215443232682177114073648553934898716561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215443232682177114073648553934898716560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P03LogPositive.lo = N3.frac (1262830980847) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P03LogPositive.hi = N3.frac (1262830980853) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P03LogValue.lo = N3.frac (1262830980847) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P03LogValue.hi = N3.frac (1262830980853) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1262830980847 : Int) * 1099511627776 = (1262830980847 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P03LogPositive.lo = q11EdgeS002G013082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1262830980853 : Int) * 1099511627776 = (1262830980853 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P03LogPositive.hi = q11EdgeS002G013082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P03AtanMagnitude : Rat := ((34714835180943423831 : Rat) / 3213012767187500000)
def q11EdgeS002G013082P03AtanReduced : Rat := ((3213012767187500000 : Rat) / 34714835180943423831)
def q11EdgeS002G013082P03AtanRatio : Rat := ((3213012767187500000 : Rat) / 34714835180943423831)
def q11EdgeS002G013082P03AtanDown : Rat := ((1590073487 : Rat) / 17179869184)
def q11EdgeS002G013082P03AtanUp : Rat := ((101764703169 : Rat) / 1099511627776)
def q11EdgeS002G013082P03AtanIndex : Nat := 0
theorem q11EdgeS002G013082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P03AtanArgument = q11EdgeS002G013082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P03AtanArgument = N3.frac (34714835180943423831) (3213012767187500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3213012767187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213012767187499999 rfl
  have hInt5 : (0 : Int) * 3213012767187500000 ≤ (34714835180943423831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34714835180943423831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P03AtanMagnitude = N3.frac (34714835180943423831) (3213012767187500000) := rfl
  have hInt8 : (3213012767187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3213012767187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34714835180943423831 : Int) * 3213012767187500000 = (34714835180943423831 : Int) * 3213012767187500000 := rfl
  have hBridge11 : q11EdgeS002G013082P03AtanArgument = q11EdgeS002G013082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P03AtanMagnitude = q11EdgeS002G013082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P03AtanMagnitude = N3.frac (34714835180943423831) (3213012767187500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3213012767187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213012767187499999 rfl
  have hInt5 : (1 : Int) * 3213012767187500000 < (34714835180943423831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31501822413755923830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3213012767187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3213012767187500000 * (34714835180943423831 : Int) = (3213012767187500000 : Int) * 1 * (34714835180943423831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P03AtanMagnitude) = N3.frac (3213012767187500000) (34714835180943423831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P03AtanReduced = N3.frac (3213012767187500000) (34714835180943423831) := rfl
  have hInt14 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3213012767187500000 : Int) * 34714835180943423831 = (3213012767187500000 : Int) * 34714835180943423831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P03AtanMagnitude) = q11EdgeS002G013082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P03AtanIndex_exact : atIdx q11EdgeS002G013082P03AtanReduced = q11EdgeS002G013082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P03AtanReduced = N3.frac (3213012767187500000) (34714835180943423831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34714835180943423831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34714835180943423830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3213012767187500000 : Int) * 8 < (1 : Int) * 34714835180943423831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9010733043443423830 rfl
  have hBridge13 : q11EdgeS002G013082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P03AtanIndex]
theorem q11EdgeS002G013082P03AtanRatio_exact : (q11EdgeS002G013082P03AtanReduced - (q11EdgeS002G013082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P03AtanReduced * ((q11EdgeS002G013082P03AtanIndex : Rat) / 4)) = q11EdgeS002G013082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P03AtanReduced = N3.frac (3213012767187500000) (34714835180943423831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3213012767187500000 : Int) * 1 - (0 : Int) * 34714835180943423831) * (34714835180943423831 : Int) = (3213012767187500000 : Int) * 34714835180943423831 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P03AtanReduced - ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3213012767187500000) (34714835180943423831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3213012767187500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34714835180943423831 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P03AtanReduced * ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P03AtanReduced * ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3213012767187500000 : Int) * 1 * (34714835180943423831 : Int) = (3213012767187500000 : Int) * 34714835180943423831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P03AtanReduced - ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P03AtanReduced * ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3213012767187500000) (34714835180943423831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P03AtanRatio = N3.frac (3213012767187500000) (34714835180943423831) := rfl
  have hInt35 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34714835180943423831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3213012767187500000 : Int) * 34714835180943423831 = (3213012767187500000 : Int) * 34714835180943423831 := rfl
  have hBridge38 : ((q11EdgeS002G013082P03AtanReduced - ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P03AtanReduced * ((q11EdgeS002G013082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P03AtanDown_exact : rdn q11EdgeS002G013082P03AtanRatio = q11EdgeS002G013082P03AtanDown := by
  have hBridge1 : q11EdgeS002G013082P03AtanRatio = N3.frac (3213012767187500000) (34714835180943423831) := rfl
  have hInt2 : 0 < (34714835180943423831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101764703168 : Int) * 34714835180943423831 ≤ (3213012767187500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647150036667603392 rfl
  have hInt4 : (3213012767187500000 : Int) * 1099511627776 < ((101764703168 : Int)+1) * 34714835180943423831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34067685144275820438 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P03AtanRatio) = N3.frac (101764703168) 1099511627776 := root129_rdn_cert (101764703168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101764703168 : Int) * 17179869184 = (1590073487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P03AtanRatio) = q11EdgeS002G013082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P03AtanUp_exact : rup q11EdgeS002G013082P03AtanRatio = q11EdgeS002G013082P03AtanUp := by
  have hBridge1 : q11EdgeS002G013082P03AtanRatio = N3.frac (3213012767187500000) (34714835180943423831) := rfl
  have hInt2 : 0 < (34714835180943423831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101764703169 : Int)-1) * 34714835180943423831 < (3213012767187500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647150036667603391 rfl
  have hInt4 : (3213012767187500000 : Int) * 1099511627776 ≤ (101764703169 : Int) * 34714835180943423831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34067685144275820439 rfl
  have hBridge5 : (rup q11EdgeS002G013082P03AtanRatio) = N3.frac (101764703169) 1099511627776 := root129_rup_cert (101764703169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P03AtanUp = N3.frac (101764703169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101764703169 : Int) * 1099511627776 = (101764703169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P03AtanRatio) = q11EdgeS002G013082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P03AtanH0 : Rat := ((7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS002G013082P03AtanH1 : Rat := ((8720000324823368880422479098614954669215440178474663430275665097374933227798730140603 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS002G013082P03AtanH2 : Rat := ((17709427113347495162342075580922619278402196266639045629732655333 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS002G013082P03AtanH3 : Rat := ((8567059138642667372624297848728020072574079 : Rat) / (693 * 2 ^ 136))
def q11EdgeS002G013082P03AtanH4 : Rat := ((3223871953726338031895 : Rat) / (99 * 2 ^ 68))
def q11EdgeS002G013082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P03AtanP1 : Rat := ((2528333694060339169 : Rat) / (1 * 2 ^ 68))
def q11EdgeS002G013082P03AtanP2 : Rat := ((6392471268520800744104961387315610561 : Rat) / (1 * 2 ^ 136))
def q11EdgeS002G013082P03AtanP3 : Rat := ((16162300496513778465379766724232917412446253415978363809 : Rat) / (1 * 2 ^ 204))
def q11EdgeS002G013082P03AtanP4 : Rat := ((40863688918863935410359205504389201791361223874793332381568426240214734721 : Rat) / (1 * 2 ^ 272))
def q11EdgeS002G013082P03AtanP5 : Rat := ((103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849 : Rat) / (1 * 2 ^ 340))
def q11EdgeS002G013082P03AtanP6 : Rat := ((261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS002G013082P03AtanH6_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 6 0 = q11EdgeS002G013082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P03AtanH5_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 5 1 = q11EdgeS002G013082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2528333694060339169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH6)) = q11EdgeS002G013082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P03AtanDown ^ 2) 5 0 q11EdgeS002G013082P03AtanH6 q11EdgeS002G013082P03AtanH5 q11EdgeS002G013082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_de349f27967e7d12 : q11EdgeS002G013082P03AtanH4 = N3.frac (3223871953726338031895) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanH4_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 4 2 = q11EdgeS002G013082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH4 = N3.frac (3223871953726338031895) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_de349f27967e7d12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2528333694060339169 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-2528333694060339169 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH5) = N3.frac (-2528333694060339169) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-2528333694060339169 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3223871953726338031895 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH5)) = N3.frac (3223871953726338031895) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3223871953726338031895 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3223871953726338031895 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH5)) = q11EdgeS002G013082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P03AtanDown ^ 2) 4 1 q11EdgeS002G013082P03AtanH5 q11EdgeS002G013082P03AtanH4 q11EdgeS002G013082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5d0f0775fee93b43 : q11EdgeS002G013082P03AtanH3 = N3.frac (8567059138642667372624297848728020072574079) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanH3_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 3 3 = q11EdgeS002G013082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH3 = N3.frac (8567059138642667372624297848728020072574079) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5d0f0775fee93b43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P03AtanH4 = N3.frac (3223871953726338031895) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_de349f27967e7d12
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2528333694060339169 : Int) * (3223871953726338031895 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-8151024085942435055924028860387639795255 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH4) = N3.frac (-8151024085942435055924028860387639795255) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-8151024085942435055924028860387639795255 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8567059138642667372624297848728020072574079 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH4)) = N3.frac (8567059138642667372624297848728020072574079) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8567059138642667372624297848728020072574079 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8567059138642667372624297848728020072574079 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH4)) = q11EdgeS002G013082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P03AtanDown ^ 2) 3 2 q11EdgeS002G013082P03AtanH4 q11EdgeS002G013082P03AtanH3 q11EdgeS002G013082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4dbc7a329f15fb73 : q11EdgeS002G013082P03AtanH2 = N3.frac (17709427113347495162342075580922619278402196266639045629732655333) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanH2_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 2 4 = q11EdgeS002G013082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH2 = N3.frac (17709427113347495162342075580922619278402196266639045629732655333) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_4dbc7a329f15fb73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P03AtanH3 = N3.frac (8567059138642667372624297848728020072574079) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_5d0f0775fee93b43
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2528333694060339169 : Int) * (8567059138642667372624297848728020072574079 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-21660384279237802573440019791238331672798105684912265617800351 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH3) = N3.frac (-21660384279237802573440019791238331672798105684912265617800351) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-21660384279237802573440019791238331672798105684912265617800351 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17709427113347495162342075580922619278402196266639045629732655333 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH3)) = N3.frac (17709427113347495162342075580922619278402196266639045629732655333) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17709427113347495162342075580922619278402196266639045629732655333 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17709427113347495162342075580922619278402196266639045629732655333 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH3)) = q11EdgeS002G013082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P03AtanDown ^ 2) 2 3 q11EdgeS002G013082P03AtanH3 q11EdgeS002G013082P03AtanH2 q11EdgeS002G013082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba31226b3ee48e43 : q11EdgeS002G013082P03AtanH1 = N3.frac (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanH1_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 1 5 = q11EdgeS002G013082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH1 = N3.frac (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_ba31226b3ee48e43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P03AtanH2 = N3.frac (17709427113347495162342075580922619278402196266639045629732655333) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_4dbc7a329f15fb73
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2528333694060339169 : Int) * (17709427113347495162342075580922619278402196266639045629732655333 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-44775341273182201264936926311468522862606302405106675372160423126763840216956638277 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH2) = N3.frac (-44775341273182201264936926311468522862606302405106675372160423126763840216956638277) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-44775341273182201264936926311468522862606302405106675372160423126763840216956638277 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH2)) = N3.frac (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH2)) = q11EdgeS002G013082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P03AtanDown ^ 2) 1 4 q11EdgeS002G013082P03AtanH2 q11EdgeS002G013082P03AtanH1 q11EdgeS002G013082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2ab48734d39049a : q11EdgeS002G013082P03AtanH0 = N3.frac (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanH0_exact : hsum (-q11EdgeS002G013082P03AtanDown ^ 2) 0 6 = q11EdgeS002G013082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge8 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (-2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P03AtanH0 = N3.frac (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a2ab48734d39049a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P03AtanH1 = N3.frac (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_ba31226b3ee48e43
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2528333694060339169 : Int) * (8720000324823368880422479098614954669215440178474663430275665097374933227798730140603 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-22047070633468025712242783010064091380190317363991994618413956652890357703741614417295785453421238178907 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH1) = N3.frac (-22047070633468025712242783010064091380190317363991994618413956652890357703741614417295785453421238178907) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-22047070633468025712242783010064091380190317363991994618413956652890357703741614417295785453421238178907 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH1)) = N3.frac (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P03AtanDown ^ 2)) * q11EdgeS002G013082P03AtanH1)) = q11EdgeS002G013082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P03AtanDown ^ 2) 0 5 q11EdgeS002G013082P03AtanH1 q11EdgeS002G013082P03AtanH0 q11EdgeS002G013082P03AtanH1_exact hBridge33
theorem q11EdgeS002G013082P03AtanP0_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6b8aa3742ef427bf : q11EdgeS002G013082P03AtanP1 = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanP1_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP1 = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_6b8aa3742ef427bf
  have hBridge2 : q11EdgeS002G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge10 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2528333694060339169 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03AtanP0 * (q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2528333694060339169 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (2528333694060339169 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P03AtanP0 * (q11EdgeS002G013082P03AtanDown ^ 2)) = q11EdgeS002G013082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03AtanDown ^ 2) 0 q11EdgeS002G013082P03AtanP0 q11EdgeS002G013082P03AtanP1 q11EdgeS002G013082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_64c111b80d1a59d2 : q11EdgeS002G013082P03AtanP2 = N3.frac (6392471268520800744104961387315610561) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanP2_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP2 = N3.frac (6392471268520800744104961387315610561) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_64c111b80d1a59d2
  have hBridge2 : q11EdgeS002G013082P03AtanP1 = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_6b8aa3742ef427bf
  have hBridge3 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge10 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2528333694060339169 : Int) * (2528333694060339169 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (6392471268520800744104961387315610561 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03AtanP1 * (q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (6392471268520800744104961387315610561) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6392471268520800744104961387315610561 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (6392471268520800744104961387315610561 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P03AtanP1 * (q11EdgeS002G013082P03AtanDown ^ 2)) = q11EdgeS002G013082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03AtanDown ^ 2) 1 q11EdgeS002G013082P03AtanP1 q11EdgeS002G013082P03AtanP2 q11EdgeS002G013082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5c5ec2d43b3bd89b : q11EdgeS002G013082P03AtanP3 = N3.frac (16162300496513778465379766724232917412446253415978363809) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanP3_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP3 = N3.frac (16162300496513778465379766724232917412446253415978363809) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5c5ec2d43b3bd89b
  have hBridge2 : q11EdgeS002G013082P03AtanP2 = N3.frac (6392471268520800744104961387315610561) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_64c111b80d1a59d2
  have hBridge3 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge10 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6392471268520800744104961387315610561 : Int) * (2528333694060339169 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (16162300496513778465379766724232917412446253415978363809 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03AtanP2 * (q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (16162300496513778465379766724232917412446253415978363809) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16162300496513778465379766724232917412446253415978363809 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (16162300496513778465379766724232917412446253415978363809 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P03AtanP2 * (q11EdgeS002G013082P03AtanDown ^ 2)) = q11EdgeS002G013082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03AtanDown ^ 2) 2 q11EdgeS002G013082P03AtanP2 q11EdgeS002G013082P03AtanP3 q11EdgeS002G013082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f5f0abde06aa5b32 : q11EdgeS002G013082P03AtanP4 = N3.frac (40863688918863935410359205504389201791361223874793332381568426240214734721) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanP4_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP4 = N3.frac (40863688918863935410359205504389201791361223874793332381568426240214734721) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_f5f0abde06aa5b32
  have hBridge2 : q11EdgeS002G013082P03AtanP3 = N3.frac (16162300496513778465379766724232917412446253415978363809) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5c5ec2d43b3bd89b
  have hBridge3 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge10 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16162300496513778465379766724232917412446253415978363809 : Int) * (2528333694060339169 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (40863688918863935410359205504389201791361223874793332381568426240214734721 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03AtanP3 * (q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (40863688918863935410359205504389201791361223874793332381568426240214734721) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40863688918863935410359205504389201791361223874793332381568426240214734721 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (40863688918863935410359205504389201791361223874793332381568426240214734721 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P03AtanP3 * (q11EdgeS002G013082P03AtanDown ^ 2)) = q11EdgeS002G013082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03AtanDown ^ 2) 3 q11EdgeS002G013082P03AtanP3 q11EdgeS002G013082P03AtanP4 q11EdgeS002G013082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d6d463320456995 : q11EdgeS002G013082P03AtanP5 = N3.frac (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanP5_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP5 = N3.frac (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_0d6d463320456995
  have hBridge2 : q11EdgeS002G013082P03AtanP4 = N3.frac (40863688918863935410359205504389201791361223874793332381568426240214734721) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_f5f0abde06aa5b32
  have hBridge3 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge10 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40863688918863935410359205504389201791361223874793332381568426240214734721 : Int) * (2528333694060339169 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03AtanP4 * (q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P03AtanP4 * (q11EdgeS002G013082P03AtanDown ^ 2)) = q11EdgeS002G013082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03AtanDown ^ 2) 4 q11EdgeS002G013082P03AtanP4 q11EdgeS002G013082P03AtanP5 q11EdgeS002G013082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_34a81bda1db271ab : q11EdgeS002G013082P03AtanP6 = N3.frac (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanP6_exact : (q11EdgeS002G013082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P03AtanP6 = N3.frac (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_34a81bda1db271ab
  have hBridge2 : q11EdgeS002G013082P03AtanP5 = N3.frac (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_0d6d463320456995
  have hBridge3 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1590073487 : Int) * (1590073487 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (2528333694060339169 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P03AtanDown ^ 2) = (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanDown) := pow_two q11EdgeS002G013082P03AtanDown
  have hBridge10 : (q11EdgeS002G013082P03AtanDown ^ 2) = N3.frac (2528333694060339169) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103317041557163801131089654206548232230498810736381267174288706352333281346348340848620586849 : Int) * (2528333694060339169 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P03AtanP5 * (q11EdgeS002G013082P03AtanDown ^ 2)) = N3.frac (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P03AtanP5 * (q11EdgeS002G013082P03AtanDown ^ 2)) = q11EdgeS002G013082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P03AtanDown ^ 2) 5 q11EdgeS002G013082P03AtanP5 q11EdgeS002G013082P03AtanP6 q11EdgeS002G013082P03AtanP5_exact hBridge19
def q11EdgeS002G013082P03AtanSeries : QI := ⟨((47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Rat) / (45045 * 2 ^ 442)), ((47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS002G013082P03AtanShifted : QI := ⟨((47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Rat) / (45045 * 2 ^ 442)), ((47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS002G013082P03AtanPositive : QI := ⟨((14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453 : Rat) / (859165191650390625 * 2 ^ 442)), ((14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS002G013082P03AtanValue : QI := ⟨((203204152727 : Rat) / 137438953472), ((812816610909 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1a355b6db106ca1f : q11EdgeS002G013082P03AtanSeries.lo = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23f59aa4a53cdb37 : q11EdgeS002G013082P03AtanSeries.hi = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanSeries_exact : atser q11EdgeS002G013082P03AtanRatio = q11EdgeS002G013082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P03AtanRatio q11EdgeS002G013082P03AtanDown q11EdgeS002G013082P03AtanUp q11EdgeS002G013082P03AtanH0 q11EdgeS002G013082P03AtanP6 q11EdgeS002G013082P03AtanSeries
    q11EdgeS002G013082P03AtanDown_exact q11EdgeS002G013082P03AtanUp_exact q11EdgeS002G013082P03AtanH0_exact q11EdgeS002G013082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03AtanDown = N3.frac (1590073487) (17179869184) := rfl
  have hBridge5 : q11EdgeS002G013082P03AtanUp = N3.frac (101764703169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P03AtanH0 = N3.frac (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a2ab48734d39049a
  have hBridge7 : q11EdgeS002G013082P03AtanP6 = N3.frac (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_34a81bda1db271ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1590073487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1590073487 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1590073487 : Int) * (7738668461012623563869294719159595332311311330554068643810048278186648475935516061327444728732697417984933 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (12305051544539265901220016666324783459557170576916717570500404431334590178974021610779435888615769274331198928771371 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanH0) = N3.frac (12305051544539265901220016666324783459557170576916717570500404431334590178974021610779435888615769274331198928771371) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1590073487 : Int) * (261219957339609529907947013422355940783827392302929024122491830482739629452939005436045843223714511212760988481 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) = N3.frac (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) / (13 : Rat)) = N3.frac (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12305051544539265901220016666324783459557170576916717570500404431334590178974021610779435888615769274331198928771371 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanH0) - ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) / (13 : Rat))) = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12305051544539265901220016666324783459557170576916717570500404431334590178974021610779435888615769274331198928771371 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (415358928440984168439160096643721314517305934885235313699957700024702695917322626772005369426587053936575463851550503247 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (47213532424432854960085483435007315341663200215580003254044675842538766446840838463345462896968976570912639277898164264558191485511542343 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanH0) + ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) / (13 : Rat))) = N3.frac (47213532424432854960085483435007315341663200215580003254044675842538766446840838463345462896968976570912639277898164264558191485511542343) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((101764703169 : Int) * 17179869184 - (1590073487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS002G013082P03AtanUp - q11EdgeS002G013082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((47213532424432854960085483435007315341663200215580003254044675842538766446840838463345462896968976570912639277898164264558191485511542343 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanH0) + ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P03AtanUp - q11EdgeS002G013082P03AtanDown)) = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P03AtanSeries.lo = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1a355b6db106ca1f
  have hBridge52 : q11EdgeS002G013082P03AtanSeries.hi = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_23f59aa4a53cdb37
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanH0) - ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) / (13 : Rat))) = q11EdgeS002G013082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanH0) + ((q11EdgeS002G013082P03AtanDown * q11EdgeS002G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P03AtanUp - q11EdgeS002G013082P03AtanDown)) = q11EdgeS002G013082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cb69e5a4f1f7c1c9 : q11EdgeS002G013082P03AtanShifted.lo = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d8434635705e0b7 : q11EdgeS002G013082P03AtanShifted.hi = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanShifted_exact : atanS q11EdgeS002G013082P03AtanReduced = q11EdgeS002G013082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P03AtanReduced q11EdgeS002G013082P03AtanRatio q11EdgeS002G013082P03AtanIndex q11EdgeS002G013082P03AtanSeries q11EdgeS002G013082P03AtanShifted
    q11EdgeS002G013082P03AtanIndex_exact q11EdgeS002G013082P03AtanRatio_exact q11EdgeS002G013082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03AtanSeries.lo = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1a355b6db106ca1f
  have hBridge5 : q11EdgeS002G013082P03AtanSeries.hi = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_23f59aa4a53cdb37
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P03AtanSeries.lo) = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P03AtanSeries.hi) = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P03AtanShifted.lo = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cb69e5a4f1f7c1c9
  have hBridge17 : q11EdgeS002G013082P03AtanShifted.hi = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_8d8434635705e0b7
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P03AtanSeries.lo) = q11EdgeS002G013082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P03AtanSeries.hi) = q11EdgeS002G013082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cfcf1a1e330f2180 : q11EdgeS002G013082P03AtanPositive.lo = N3.frac (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84c882ed521b90e0 : q11EdgeS002G013082P03AtanPositive.hi = N3.frac (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P03AtanPositive_exact : atanP q11EdgeS002G013082P03AtanMagnitude = q11EdgeS002G013082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P03AtanMagnitude q11EdgeS002G013082P03AtanReduced q11EdgeS002G013082P03AtanShifted q11EdgeS002G013082P03AtanPositive
    q11EdgeS002G013082P03AtanReduced_exact q11EdgeS002G013082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03AtanMagnitude = N3.frac (34714835180943423831) (3213012767187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3213012767187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213012767187499999 rfl
  have hInt7 : (1 : Int) * 3213012767187500000 < (34714835180943423831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31501822413755923830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P03AtanShifted.lo = N3.frac (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cb69e5a4f1f7c1c9
  have hBridge24 : q11EdgeS002G013082P03AtanShifted.hi = N3.frac (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_8d8434635705e0b7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (47213532424898124743119182624691518858074702895096729643796645335080594649702332351880457343417346070666654512366285298084241128868030023 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P03AtanShifted.hi) = N3.frac (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (47213532424429976522711387414720031962193459226870398323915921161814825739979667273662755851165446573702513029614383796593700240524040633 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P03AtanShifted.lo) = N3.frac (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P03AtanPositive.lo = N3.frac (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cfcf1a1e330f2180
  have hBridge46 : q11EdgeS002G013082P03AtanPositive.hi = N3.frac (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_84c882ed521b90e0
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P03AtanShifted.hi) = q11EdgeS002G013082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P03AtanShifted.lo) = q11EdgeS002G013082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P03AtanValue_exact : atanI q11EdgeS002G013082P03AtanArgument = q11EdgeS002G013082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P03AtanArgument q11EdgeS002G013082P03AtanMagnitude q11EdgeS002G013082P03AtanPositive q11EdgeS002G013082P03AtanValue
    q11EdgeS002G013082P03AtanMagnitude_exact q11EdgeS002G013082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03AtanArgument = N3.frac (34714835180943423831) (3213012767187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3213012767187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3213012767187499999 rfl
  have hInt7 : (0 : Int) * 3213012767187500000 ≤ (34714835180943423831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34714835180943423831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P03AtanPositive.lo = N3.frac (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cfcf1a1e330f2180
  have hBridge10 : q11EdgeS002G013082P03AtanPositive.hi = N3.frac (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_84c882ed521b90e0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625633221816 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4276167489482073249781251990889204178805758718207662641667653559326899402303702457256592973254127592607138314700376065009865829942498473099884681494528 rfl
  have hInt13 : (14426384285104896770139480520401668319505324507069770325357802257638067077707704215332963097429597550848659519974896887282164071189224835114510004562453 : Int) * 1099511627776 < ((1625633221816 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5481247070804809980664815737604952494732859099003560610563147433546976910985704276324316958227197977345751302311844551633582680931101526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P03AtanPositive.lo) = N3.frac (1625633221816) 1099511627776 := root129_rdn_cert (1625633221816 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625633221818 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4336532750083629251487792460353432972023777809635539514558731106462231344753750529924865073430641611826790596052626591269937250692021221083260540420095 rfl
  have hInt17 : (14426384285113825988869751724252668754637223342191777762623366825248632030900519160052156192150873600190471187146950073921955010217126311999912305710571 : Int) * 1099511627776 ≤ (1625633221818 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5420881810203253978958275268140723701514840007575683737672069886411644968535656203656044858050683958126099020959594025373511260181578778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS002G013082P03AtanPositive.hi) = N3.frac (1625633221818) 1099511627776 := root129_rup_cert (1625633221818 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P03AtanValue.lo = N3.frac (203204152727) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G013082P03AtanValue.hi = N3.frac (812816610909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625633221816 : Int) * 137438953472 = (203204152727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P03AtanPositive.lo) = q11EdgeS002G013082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625633221818 : Int) * 549755813888 = (812816610909 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P03AtanPositive.hi) = q11EdgeS002G013082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P03 : EV := ⟨⟨((-561668533649 : Rat) / 1099511627776), ((-280834266821 : Rat) / 549755813888)⟩, ⟨((1262830980847 : Rat) / 2199023255552), ((1262830980853 : Rat) / 2199023255552)⟩, ⟨((203204152727 : Rat) / 137438953472), ((812816610909 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G013082P03AtU_exact : edge q11EdgeS002G013082P03U q11EdgeS002G013082Y = q11EdgeS002G013082P03 := by
  refine q11Edge082_exact q11EdgeS002G013082P03U q11EdgeS002G013082Y q11EdgeS002G013082P03LogArgument q11EdgeS002G013082P03AtanArgument q11EdgeS002G013082P03LogValue q11EdgeS002G013082P03AtanValue q11EdgeS002G013082P03
    q11EdgeS002G013082P03LogArgument_exact q11EdgeS002G013082P03AtanArgument_exact q11EdgeS002G013082P03LogValue_exact q11EdgeS002G013082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P03U = N3.frac (34714835180943423831) (19632041497751001250) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (19632041497751001250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19632041497751001249 rfl
  have hInt18 : (0 : Int) * 19632041497751001250 ≤ (34714835180943423831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34714835180943423831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P03LogValue.lo = N3.frac (1262830980847) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P03LogValue.hi = N3.frac (1262830980853) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1262830980847 : Int) * (2199023255552 : Int) = (1262830980847 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) = N3.frac (1262830980847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1262830980853 : Int) * (2199023255552 : Int) = (1262830980853 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) = N3.frac (1262830980853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P03AtanValue.lo = N3.frac (203204152727) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G013082P03AtanValue.hi = N3.frac (812816610909) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1262830980847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936192274705 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) - (1 : Rat)) = N3.frac (-936192274705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8634263161503273771008524288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34714835180943423831 : Int) * (-936192274705 : Int) * (8634263161503273771008524288000 : Int) = (-6499952102811316844850959098971 : Int) * 19632041497751001250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) - (1 : Rat))) = N3.frac (-6499952102811316844850959098971) (8634263161503273771008524288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3290496631670454943219712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (203204152727 : Int) * (3290496631670454943219712 : Int) = (796216508606548346640625 : Int) * 15705633198200801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.lo) = N3.frac (796216508606548346640625) (3290496631670454943219712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8634263161503273771008524288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3290496631670454943219712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8634263161503273771008524288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6499952102811316844850959098971 : Int) * 3290496631670454943219712 + (796216508606548346640625 : Int) * 8634263161503273771008524288000) * (8634263161503273771008524288000 : Int) = (-4410679984227733983265959098971 : Int) * 8634263161503273771008524288000 * 3290496631670454943219712 := rfl
  have hBridge57 : ((q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.lo)) = N3.frac (-4410679984227733983265959098971) (8634263161503273771008524288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1262830980853 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936192274699 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) - (1 : Rat)) = N3.frac (-936192274699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19632041497751001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34714835180943423831 : Int) * (-936192274699 : Int) * (43171315807516368855042621440000 : Int) = (-32499760513848295213169134951869 : Int) * 19632041497751001250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) - (1 : Rat))) = N3.frac (-32499760513848295213169134951869) (43171315807516368855042621440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (812816610909 : Int) * (539641447593954610688032768 : Int) = (130579507411634579487421875 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.hi) = N3.frac (130579507411634579487421875) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32499760513848295213169134951869 : Int) * 539641447593954610688032768 + (130579507411634579487421875 : Int) * 43171315807516368855042621440000) * (43171315807516368855042621440000 : Int) = (-22053399920917528854175384951869 : Int) * 43171315807516368855042621440000 * 539641447593954610688032768 := rfl
  have hBridge77 : ((q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.hi)) = N3.frac (-22053399920917528854175384951869) (43171315807516368855042621440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8634263161503273771008524288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-561668533649 : Int) * 8634263161503273771008524288000 ≤ (-4410679984227733983265959098971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3864847250693411080919270293504 rfl
  have hInt80 : (-4410679984227733983265959098971 : Int) * 1099511627776 < ((-561668533649 : Int)+1) * 8634263161503273771008524288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4769415910809862690089253994495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.lo))) = N3.frac (-561668533649) 1099511627776 := root129_rdn_cert (-561668533649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43171315807516368855042621440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-561668533642 : Int)-1) * 43171315807516368855042621440000 < (-22053399920917528854175384951869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3443510625878367850653502406655 rfl
  have hInt84 : (-22053399920917528854175384951869 : Int) * 1099511627776 ≤ (-561668533642 : Int) * 43171315807516368855042621440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39727805181638001004389119033344 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.hi))) = N3.frac (-561668533642) 1099511627776 := root129_rup_cert (-561668533642 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P03.g.lo = N3.frac (-561668533649) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-561668533649 : Int) * 1099511627776 = (-561668533649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.lo))) = q11EdgeS002G013082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P03.g.hi = N3.frac (-280834266821) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-561668533642 : Int) * 549755813888 = (-280834266821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P03AtanValue.hi))) = q11EdgeS002G013082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P03.l.lo = N3.frac (1262830980847) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1262830980847 : Int) * 2199023255552 = (1262830980847 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.lo) = q11EdgeS002G013082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P03.l.hi = N3.frac (1262830980853) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1262830980853 : Int) * 2199023255552 = (1262830980853 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P03LogValue.hi) = q11EdgeS002G013082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P03.a.lo = N3.frac (203204152727) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (203204152727 : Int) * 137438953472 = (203204152727 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G013082P03AtanValue.lo = q11EdgeS002G013082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P03.a.hi = N3.frac (812816610909) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812816610909 : Int) * 549755813888 = (812816610909 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G013082P03AtanValue.hi = q11EdgeS002G013082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P03_exact : edge (q11EdgeS002G013082X - pinnedEdge 3) q11EdgeS002G013082Y = q11EdgeS002G013082P03 := by
  rw [q11EdgeS002G013082P03U_exact]
  exact q11EdgeS002G013082P03AtU_exact

end Li2Lean.P0.Q11Data
end
