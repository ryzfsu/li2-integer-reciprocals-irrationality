/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082P07U : Rat := ((787170033969606289747 : Rat) / 635747307112918530625)
def q11EdgeS003G018082P07LogArgument : Rat := ((654861633148996161666045022918943317324009 : Rat) / 404174638501327552523232148308509062890625)
def q11EdgeS003G018082P07AtanArgument : Rat := ((787170033969606289747 : Rat) / 187683165918750000000)
theorem q11EdgeS003G018082P07U_exact : q11EdgeS003G018082X - pinnedEdge 7 = q11EdgeS003G018082P07U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (36 : Int) * 5085978456903348245000) * (635747307112918530625 : Int) = (787170033969606289747 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 7) = N3.frac (787170033969606289747) (635747307112918530625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P07U = N3.frac (787170033969606289747) (635747307112918530625) := rfl
  have hInt9 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (787170033969606289747 : Int) * 635747307112918530625 = (787170033969606289747 : Int) * 635747307112918530625 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 7) = q11EdgeS003G018082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P07LogArgument_exact : q11EdgeS003G018082P07U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P07LogArgument := by
  have hBridge1 : q11EdgeS003G018082P07U = N3.frac (787170033969606289747) (635747307112918530625) := rfl
  have hInt2 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (787170033969606289747 : Int) * (787170033969606289747 : Int) * (404174638501327552523232148308509062890625 : Int) = (619636662379711120134443460418943317324009 : Int) * 635747307112918530625 * 635747307112918530625 := rfl
  have hBridge6 : (q11EdgeS003G018082P07U * q11EdgeS003G018082P07U) = N3.frac (619636662379711120134443460418943317324009) (404174638501327552523232148308509062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07U ^ 2) = (q11EdgeS003G018082P07U * q11EdgeS003G018082P07U) := pow_two q11EdgeS003G018082P07U
  have hBridge8 : (q11EdgeS003G018082P07U ^ 2) = N3.frac (619636662379711120134443460418943317324009) (404174638501327552523232148308509062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((619636662379711120134443460418943317324009 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 404174638501327552523232148308509062890625) * (404174638501327552523232148308509062890625 : Int) = (654861633148996161666045022918943317324009 : Int) * 404174638501327552523232148308509062890625 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P07U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P07LogArgument = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := rfl
  have hInt23 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (654861633148996161666045022918943317324009 : Int) * 404174638501327552523232148308509062890625 = (654861633148996161666045022918943317324009 : Int) * 404174638501327552523232148308509062890625 := rfl
  have hBridge26 : ((q11EdgeS003G018082P07U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P07AtanArgument_exact : q11EdgeS003G018082P07U / q11EdgeS003G018082Y = q11EdgeS003G018082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P07U = N3.frac (787170033969606289747) (635747307112918530625) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187683165918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (787170033969606289747 : Int) * 1017195691380669649 * (187683165918750000000 : Int) = (787170033969606289747 : Int) * 635747307112918530625 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P07U / q11EdgeS003G018082Y) = N3.frac (787170033969606289747) (187683165918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P07AtanArgument = N3.frac (787170033969606289747) (187683165918750000000) := rfl
  have hInt10 : (187683165918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (187683165918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787170033969606289747 : Int) * 187683165918750000000 = (787170033969606289747 : Int) * 187683165918750000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P07U / q11EdgeS003G018082Y) = q11EdgeS003G018082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P07LogK : Int := 1
def q11EdgeS003G018082P07LogDown : Rat := ((890738695161 : Rat) / 1099511627776)
def q11EdgeS003G018082P07LogUp : Rat := ((445369347581 : Rat) / 549755813888)
def q11EdgeS003G018082P07LogY : Rat := ((-208772932615 : Rat) / 1990250322937)
theorem q11EdgeS003G018082P07LogK_exact : logRed q11EdgeS003G018082P07LogArgument = q11EdgeS003G018082P07LogK := by
  have hBridge1 : q11EdgeS003G018082P07LogArgument = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := rfl
  have hInt2 : (404174638501327552523232148308509062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-142900723097634947468011262629391157708861 : Int) * 654861633148996161666045022918943317324009 + (231534074609142814221034884218926512936070 : Int) * 404174638501327552523232148308509062890625 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P07LogArgument.num = (654861633148996161666045022918943317324009 : Int) ∧ q11EdgeS003G018082P07LogArgument.den = (404174638501327552523232148308509062890625 : Nat) := N3.canonical hInt2 (-142900723097634947468011262629391157708861) (231534074609142814221034884218926512936070) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 654861633148996161666045022918943317324009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (654861633148996161666045022918943317324009 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 654861633148996161666045022918943317324009 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 404174638501327552523232148308509062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (404174638501327552523232148308509062890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 404174638501327552523232148308509062890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654861633148996161666045022918943317324009 : Int) * 1 * (404174638501327552523232148308509062890625 : Int) = (654861633148996161666045022918943317324009 : Int) * 404174638501327552523232148308509062890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P07LogArgument / pow2z (0 : Int)) = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (404174638501327552523232148308509062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404174638501327552523232148308509062890624 rfl
  have hInt41 : (4 : Int) * 404174638501327552523232148308509062890625 < (654861633148996161666045022918943317324009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347886345441678274905206475522793700409526 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G018082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 654861633148996161666045022918943317324009 : Int) - (Nat.log2 404174638501327552523232148308509062890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G018082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G018082P07LogDown_exact : rdn (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK) = q11EdgeS003G018082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogArgument = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := rfl
  have hInt10 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (808349277002655105046464296617018125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654861633148996161666045022918943317324009 : Int) * 1 * (808349277002655105046464296617018125781250 : Int) = (654861633148996161666045022918943317324009 : Int) * 404174638501327552523232148308509062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK) = N3.frac (654861633148996161666045022918943317324009) (808349277002655105046464296617018125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (808349277002655105046464296617018125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (890738695161 : Int) * 808349277002655105046464296617018125781250 ≤ (654861633148996161666045022918943317324009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19777052206221412494201831722037276542734 rfl
  have hInt18 : (654861633148996161666045022918943317324009 : Int) * 1099511627776 < ((890738695161 : Int)+1) * 808349277002655105046464296617018125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788572224796433692552262464894980849238515 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK)) = N3.frac (890738695161) 1099511627776 := root129_rdn_cert (890738695161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P07LogDown = N3.frac (890738695161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (890738695161 : Int) * 1099511627776 = (890738695161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK)) = q11EdgeS003G018082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P07LogUp_exact : rup (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK) = q11EdgeS003G018082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogArgument = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := rfl
  have hInt10 : (404174638501327552523232148308509062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (808349277002655105046464296617018125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654861633148996161666045022918943317324009 : Int) * 1 * (808349277002655105046464296617018125781250 : Int) = (654861633148996161666045022918943317324009 : Int) * 404174638501327552523232148308509062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK) = N3.frac (654861633148996161666045022918943317324009) (808349277002655105046464296617018125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (808349277002655105046464296617018125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((890738695162 : Int)-1) * 808349277002655105046464296617018125781250 < (654861633148996161666045022918943317324009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19777052206221412494201831722037276542733 rfl
  have hInt18 : (654861633148996161666045022918943317324009 : Int) * 1099511627776 ≤ (890738695162 : Int) * 808349277002655105046464296617018125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788572224796433692552262464894980849238516 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK)) = N3.frac (890738695162) 1099511627776 := root129_rup_cert (890738695162 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P07LogUp = N3.frac (445369347581) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (890738695162 : Int) * 549755813888 = (445369347581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P07LogArgument / pow2z q11EdgeS003G018082P07LogK)) = q11EdgeS003G018082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P07LogY_exact : logCoordinate q11EdgeS003G018082P07LogDown = q11EdgeS003G018082P07LogY := by
  have hBridge1 : q11EdgeS003G018082P07LogDown = N3.frac (890738695161) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((890738695161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-208772932615 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P07LogDown - (1 : Rat)) = N3.frac (-208772932615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((890738695161 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1990250322937 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P07LogDown + (1 : Rat)) = N3.frac (1990250322937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-208772932615 : Int) * 1099511627776 * (1990250322937 : Int) = (-208772932615 : Int) * 1099511627776 * (1990250322937 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P07LogDown - (1 : Rat)) / (q11EdgeS003G018082P07LogDown + (1 : Rat))) = N3.frac (-208772932615) (1990250322937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P07LogDown = ((q11EdgeS003G018082P07LogDown - (1 : Rat)) / (q11EdgeS003G018082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P07LogDown = N3.frac (-208772932615) (1990250322937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt23 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-208772932615 : Int) * 1990250322937 = (-208772932615 : Int) * 1990250322937 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P07LogDown = q11EdgeS003G018082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P07LogH0 : Rat := ((678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332 : Rat) / 675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357)
def q11EdgeS003G018082P07LogH1 : Rat := ((57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591 : Rat) / 170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053)
def q11EdgeS003G018082P07LogH2 : Rat := ((43411897625781145462220478287495061758218503196485564834672108350302136847712 : Rat) / 215352271656881034337280177359555590555631296430170786433027950023884752844185)
def q11EdgeS003G018082P07LogH3 : Rat := ((1566751792336528349065992540749913307367014024663439 : Rat) / 10873367004480351510195634513117775433490715393069973)
def q11EdgeS003G018082P07LogH4 : Rat := ((43964335063993166648009684 : Rat) / 392148538447132446042290931)
def q11EdgeS003G018082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P07LogP1 : Rat := ((43586137392667330738225 : Rat) / 3961096347950832788305969)
def q11EdgeS003G018082P07LogP2 : Rat := ((1899751372812473300148804602732579923476150625 : Rat) / 15690284277749424978637279239708189658716761028961)
def q11EdgeS003G018082P07LogP3 : Rat := ((82802824347312837197680356461140610957145157789128823604762545140625 : Rat) / 62150727750903617413356472542440285874641066790814079778651645028538168209)
def q11EdgeS003G018082P07LogP4 : Rat := ((3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625 : Rat) / 246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521)
def q11EdgeS003G018082P07LogP5 : Rat := ((157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625 : Rat) / 975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849)
def q11EdgeS003G018082P07LogP6 : Rat := ((6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625 : Rat) / 3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681)
theorem q11EdgeS003G018082P07LogH6_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 6 0 = q11EdgeS003G018082P07LogH6 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P07LogH5_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 5 1 = q11EdgeS003G018082P07LogH5 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43586137392667330738225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3961096347950832788305969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH6)) = q11EdgeS003G018082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 5 0 q11EdgeS003G018082P07LogH6 q11EdgeS003G018082P07LogH5 q11EdgeS003G018082P07LogH6_exact hBridge32
theorem q11EdgeS003G018082P07LogH4_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 4 2 = q11EdgeS003G018082P07LogH4 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH4 = N3.frac (43964335063993166648009684) (392148538447132446042290931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43572059827459160671365659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43586137392667330738225 : Int) * (1 : Int) * (43572059827459160671365659 : Int) = (43586137392667330738225 : Int) * 3961096347950832788305969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH5) = N3.frac (43586137392667330738225) (43572059827459160671365659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43572059827459160671365659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392148538447132446042290931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43572059827459160671365659 + (43586137392667330738225 : Int) * 9) * (392148538447132446042290931 : Int) = (43964335063993166648009684 : Int) * 9 * 43572059827459160671365659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH5)) = N3.frac (43964335063993166648009684) (392148538447132446042290931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392148538447132446042290931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392148538447132446042290931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43964335063993166648009684 : Int) * 392148538447132446042290931 = (43964335063993166648009684 : Int) * 392148538447132446042290931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH5)) = q11EdgeS003G018082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 4 1 q11EdgeS003G018082P07LogH5 q11EdgeS003G018082P07LogH4 q11EdgeS003G018082P07LogH5_exact hBridge32
theorem q11EdgeS003G018082P07LogH3_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 3 3 = q11EdgeS003G018082P07LogH3 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH3 = N3.frac (1566751792336528349065992540749913307367014024663439) (10873367004480351510195634513117775433490715393069973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P07LogH4 = N3.frac (43964335063993166648009684) (392148538447132446042290931) := rfl
  have hInt19 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392148538447132446042290931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1553338143497193072885090644731110776212959341867139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43586137392667330738225 : Int) * (43964335063993166648009684 : Int) * (1553338143497193072885090644731110776212959341867139 : Int) = (1916235548476468025843128002686075879150668970900 : Int) * 3961096347950832788305969 * 392148538447132446042290931 := rfl
  have hBridge23 : ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH4) = N3.frac (1916235548476468025843128002686075879150668970900) (1553338143497193072885090644731110776212959341867139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1553338143497193072885090644731110776212959341867139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10873367004480351510195634513117775433490715393069973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1553338143497193072885090644731110776212959341867139 + (1916235548476468025843128002686075879150668970900 : Int) * 7) * (10873367004480351510195634513117775433490715393069973 : Int) = (1566751792336528349065992540749913307367014024663439 : Int) * 7 * 1553338143497193072885090644731110776212959341867139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH4)) = N3.frac (1566751792336528349065992540749913307367014024663439) (10873367004480351510195634513117775433490715393069973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10873367004480351510195634513117775433490715393069973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10873367004480351510195634513117775433490715393069973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1566751792336528349065992540749913307367014024663439 : Int) * 10873367004480351510195634513117775433490715393069973 = (1566751792336528349065992540749913307367014024663439 : Int) * 10873367004480351510195634513117775433490715393069973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH4)) = q11EdgeS003G018082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 3 2 q11EdgeS003G018082P07LogH4 q11EdgeS003G018082P07LogH3 q11EdgeS003G018082P07LogH4_exact hBridge32
theorem q11EdgeS003G018082P07LogH2_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 2 4 = q11EdgeS003G018082P07LogH2 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH2 = N3.frac (43411897625781145462220478287495061758218503196485564834672108350302136847712) (215352271656881034337280177359555590555631296430170786433027950023884752844185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P07LogH3 = N3.frac (1566751792336528349065992540749913307367014024663439) (10873367004480351510195634513117775433490715393069973) := rfl
  have hInt19 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10873367004480351510195634513117775433490715393069973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43070454331376206867456035471911118111126259286034157286605590004776950568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43586137392667330738225 : Int) * (1566751792336528349065992540749913307367014024663439 : Int) * (43070454331376206867456035471911118111126259286034157286605590004776950568837 : Int) = (68288658880987718952888563116788729418448782090281509613303669105037255775 : Int) * 3961096347950832788305969 * 10873367004480351510195634513117775433490715393069973 := rfl
  have hBridge23 : ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH3) = N3.frac (68288658880987718952888563116788729418448782090281509613303669105037255775) (43070454331376206867456035471911118111126259286034157286605590004776950568837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43070454331376206867456035471911118111126259286034157286605590004776950568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215352271656881034337280177359555590555631296430170786433027950023884752844185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43070454331376206867456035471911118111126259286034157286605590004776950568837 + (68288658880987718952888563116788729418448782090281509613303669105037255775 : Int) * 5) * (215352271656881034337280177359555590555631296430170786433027950023884752844185 : Int) = (43411897625781145462220478287495061758218503196485564834672108350302136847712 : Int) * 5 * 43070454331376206867456035471911118111126259286034157286605590004776950568837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH3)) = N3.frac (43411897625781145462220478287495061758218503196485564834672108350302136847712) (215352271656881034337280177359555590555631296430170786433027950023884752844185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215352271656881034337280177359555590555631296430170786433027950023884752844185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215352271656881034337280177359555590555631296430170786433027950023884752844185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43411897625781145462220478287495061758218503196485564834672108350302136847712 : Int) * 215352271656881034337280177359555590555631296430170786433027950023884752844185 = (43411897625781145462220478287495061758218503196485564834672108350302136847712 : Int) * 215352271656881034337280177359555590555631296430170786433027950023884752844185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH3)) = q11EdgeS003G018082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 2 3 q11EdgeS003G018082P07LogH3 q11EdgeS003G018082P07LogH2 q11EdgeS003G018082P07LogH3_exact hBridge32
theorem q11EdgeS003G018082P07LogH1_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 1 5 = q11EdgeS003G018082P07LogH1 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH1 = N3.frac (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591) (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P07LogH2 = N3.frac (43411897625781145462220478287495061758218503196485564834672108350302136847712) (215352271656881034337280177359555590555631296430170786433027950023884752844185) := rfl
  have hInt19 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (215352271656881034337280177359555590555631296430170786433027950023884752844185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43586137392667330738225 : Int) * (43411897625781145462220478287495061758218503196485564834672108350302136847712 : Int) * (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) = (378431386878741140225967953725660467587708685765552984125541502806651447899357064946296524672438240 : Int) * 3961096347950832788305969 * 215352271656881034337280177359555590555631296430170786433027950023884752844185 := rfl
  have hBridge23 : ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH2) = N3.frac (378431386878741140225967953725660467587708685765552984125541502806651447899357064946296524672438240) (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 + (378431386878741140225967953725660467587708685765552984125541502806651447899357064946296524672438240 : Int) * 3) * (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) = (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591 : Int) * 3 * 170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH2)) = N3.frac (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591) (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591 : Int) * 170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 = (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591 : Int) * 170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH2)) = q11EdgeS003G018082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 1 4 q11EdgeS003G018082P07LogH2 q11EdgeS003G018082P07LogH1 q11EdgeS003G018082P07LogH2_exact hBridge32
theorem q11EdgeS003G018082P07LogH0_exact : hsum (q11EdgeS003G018082P07LogY ^ 2) 0 6 = q11EdgeS003G018082P07LogH0 := by
  have hBridge1 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt2 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge6 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge8 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P07LogH0 = N3.frac (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332) (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P07LogH1 = N3.frac (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591) (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053) := rfl
  have hInt19 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43586137392667330738225 : Int) * (57247171172411214703860552548677115925214563870028678443955798923221313021056770309651652996723267591 : Int) * (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) = (2495183068062259721003854750857272779852478282935966548437353874780575976143121918661658950675462966461401734339536247365975 : Int) * 3961096347950832788305969 * 170606219356597420690903753784854366372880565552789376379490772261243984719472239734116069416152488053 := rfl
  have hBridge23 : ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH1) = N3.frac (2495183068062259721003854750857272779852478282935966548437353874780575976143121918661658950675462966461401734339536247365975) (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 + (2495183068062259721003854750857272779852478282935966548437353874780575976143121918661658950675462966461401734339536247365975 : Int) * 1) * (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) = (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332 : Int) * 1 * 675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH1)) = N3.frac (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332) (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332 : Int) * 675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 = (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332 : Int) * 675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P07LogY ^ 2) * q11EdgeS003G018082P07LogH1)) = q11EdgeS003G018082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 0 5 q11EdgeS003G018082P07LogH1 q11EdgeS003G018082P07LogH0 q11EdgeS003G018082P07LogH1_exact hBridge32
theorem q11EdgeS003G018082P07LogP0_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P07LogP0 := by
  have hBridge1 : q11EdgeS003G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P07LogP1_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P07LogP1 := by
  have hBridge1 : q11EdgeS003G018082P07LogP1 = N3.frac (43586137392667330738225) (3961096347950832788305969) := rfl
  have hBridge2 : q11EdgeS003G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt4 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge8 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge10 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43586137392667330738225 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1 * 3961096347950832788305969 := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogP0 * (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43586137392667330738225 : Int) * 3961096347950832788305969 = (43586137392667330738225 : Int) * 3961096347950832788305969 := rfl
  have hBridge19 : (q11EdgeS003G018082P07LogP0 * (q11EdgeS003G018082P07LogY ^ 2)) = q11EdgeS003G018082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 0 q11EdgeS003G018082P07LogP0 q11EdgeS003G018082P07LogP1 q11EdgeS003G018082P07LogP0_exact hBridge19
theorem q11EdgeS003G018082P07LogP2_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P07LogP2 := by
  have hBridge1 : q11EdgeS003G018082P07LogP2 = N3.frac (1899751372812473300148804602732579923476150625) (15690284277749424978637279239708189658716761028961) := rfl
  have hBridge2 : q11EdgeS003G018082P07LogP1 = N3.frac (43586137392667330738225) (3961096347950832788305969) := rfl
  have hBridge3 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt4 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge8 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge10 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge9.trans hBridge8
  have hInt11 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15690284277749424978637279239708189658716761028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43586137392667330738225 : Int) * (43586137392667330738225 : Int) * (15690284277749424978637279239708189658716761028961 : Int) = (1899751372812473300148804602732579923476150625 : Int) * 3961096347950832788305969 * 3961096347950832788305969 := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogP1 * (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (1899751372812473300148804602732579923476150625) (15690284277749424978637279239708189658716761028961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15690284277749424978637279239708189658716761028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15690284277749424978637279239708189658716761028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1899751372812473300148804602732579923476150625 : Int) * 15690284277749424978637279239708189658716761028961 = (1899751372812473300148804602732579923476150625 : Int) * 15690284277749424978637279239708189658716761028961 := rfl
  have hBridge19 : (q11EdgeS003G018082P07LogP1 * (q11EdgeS003G018082P07LogY ^ 2)) = q11EdgeS003G018082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 1 q11EdgeS003G018082P07LogP1 q11EdgeS003G018082P07LogP2 q11EdgeS003G018082P07LogP1_exact hBridge19
theorem q11EdgeS003G018082P07LogP3_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P07LogP3 := by
  have hBridge1 : q11EdgeS003G018082P07LogP3 = N3.frac (82802824347312837197680356461140610957145157789128823604762545140625) (62150727750903617413356472542440285874641066790814079778651645028538168209) := rfl
  have hBridge2 : q11EdgeS003G018082P07LogP2 = N3.frac (1899751372812473300148804602732579923476150625) (15690284277749424978637279239708189658716761028961) := rfl
  have hBridge3 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt4 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge8 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge10 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge9.trans hBridge8
  have hInt11 : (15690284277749424978637279239708189658716761028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62150727750903617413356472542440285874641066790814079778651645028538168209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1899751372812473300148804602732579923476150625 : Int) * (43586137392667330738225 : Int) * (62150727750903617413356472542440285874641066790814079778651645028538168209 : Int) = (82802824347312837197680356461140610957145157789128823604762545140625 : Int) * 15690284277749424978637279239708189658716761028961 * 3961096347950832788305969 := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogP2 * (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (82802824347312837197680356461140610957145157789128823604762545140625) (62150727750903617413356472542440285874641066790814079778651645028538168209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62150727750903617413356472542440285874641066790814079778651645028538168209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62150727750903617413356472542440285874641066790814079778651645028538168209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82802824347312837197680356461140610957145157789128823604762545140625 : Int) * 62150727750903617413356472542440285874641066790814079778651645028538168209 = (82802824347312837197680356461140610957145157789128823604762545140625 : Int) * 62150727750903617413356472542440285874641066790814079778651645028538168209 := rfl
  have hBridge19 : (q11EdgeS003G018082P07LogP2 * (q11EdgeS003G018082P07LogY ^ 2)) = q11EdgeS003G018082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 2 q11EdgeS003G018082P07LogP2 q11EdgeS003G018082P07LogP3 q11EdgeS003G018082P07LogP2_exact hBridge19
theorem q11EdgeS003G018082P07LogP4_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P07LogP4 := by
  have hBridge1 : q11EdgeS003G018082P07LogP4 = N3.frac (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625) (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521) := rfl
  have hBridge2 : q11EdgeS003G018082P07LogP3 = N3.frac (82802824347312837197680356461140610957145157789128823604762545140625) (62150727750903617413356472542440285874641066790814079778651645028538168209) := rfl
  have hBridge3 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt4 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge8 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge10 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge9.trans hBridge8
  have hInt11 : (62150727750903617413356472542440285874641066790814079778651645028538168209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82802824347312837197680356461140610957145157789128823604762545140625 : Int) * (43586137392667330738225 : Int) * (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 : Int) = (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625 : Int) * 62150727750903617413356472542440285874641066790814079778651645028538168209 * 3961096347950832788305969 := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogP3 * (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625) (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625 : Int) * 246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 = (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625 : Int) * 246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 := rfl
  have hBridge19 : (q11EdgeS003G018082P07LogP3 * (q11EdgeS003G018082P07LogY ^ 2)) = q11EdgeS003G018082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 3 q11EdgeS003G018082P07LogP3 q11EdgeS003G018082P07LogP4 q11EdgeS003G018082P07LogP3_exact hBridge19
theorem q11EdgeS003G018082P07LogP5_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P07LogP5 := by
  have hBridge1 : q11EdgeS003G018082P07LogP5 = N3.frac (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625) (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849) := rfl
  have hBridge2 : q11EdgeS003G018082P07LogP4 = N3.frac (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625) (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521) := rfl
  have hBridge3 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt4 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge8 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge10 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge9.trans hBridge8
  have hInt11 : (246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3609055278502876918002231559856956850743743583920047071610416444770675205624523167687890625 : Int) * (43586137392667330738225 : Int) * (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 : Int) = (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625 : Int) * 246185020716590794647768764480309330985397641490316560432165616538591608541806983743313231480739521 * 3961096347950832788305969 := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogP4 * (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625) (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625 : Int) * 975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 = (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625 : Int) * 975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 := rfl
  have hBridge19 : (q11EdgeS003G018082P07LogP4 * (q11EdgeS003G018082P07LogY ^ 2)) = q11EdgeS003G018082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 4 q11EdgeS003G018082P07LogP4 q11EdgeS003G018082P07LogP5 q11EdgeS003G018082P07LogP4_exact hBridge19
theorem q11EdgeS003G018082P07LogP6_exact : (q11EdgeS003G018082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P07LogP6 := by
  have hBridge1 : q11EdgeS003G018082P07LogP6 = N3.frac (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625) (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681) := rfl
  have hBridge2 : q11EdgeS003G018082P07LogP5 = N3.frac (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625) (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849) := rfl
  have hBridge3 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hInt4 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge8 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge10 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge9.trans hBridge8
  have hInt11 : (975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157304779226557650938608940757000535142569181523766447152476346111785358090646812577132572473575525517174306640625 : Int) * (43586137392667330738225 : Int) * (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 : Int) = (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625 : Int) * 975162586480687908660222772417364665553983561432244755840589266097455190849802890354633711679576054746708520177144938500849 * 3961096347950832788305969 := rfl
  have hBridge15 : (q11EdgeS003G018082P07LogP5 * (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625) (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625 : Int) * 3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 = (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625 : Int) * 3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 := rfl
  have hBridge19 : (q11EdgeS003G018082P07LogP5 * (q11EdgeS003G018082P07LogY ^ 2)) = q11EdgeS003G018082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07LogY ^ 2) 5 q11EdgeS003G018082P07LogP5 q11EdgeS003G018082P07LogP6 q11EdgeS003G018082P07LogP5_exact hBridge19
def q11EdgeS003G018082P07LogPositive : QI := ⟨((265299460899 : Rat) / 549755813888), ((530598921801 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P07LogPositive_exact : logPos q11EdgeS003G018082P07LogArgument q11EdgeS003G018082P07LogK = q11EdgeS003G018082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P07LogArgument q11EdgeS003G018082P07LogK q11EdgeS003G018082P07LogDown q11EdgeS003G018082P07LogUp q11EdgeS003G018082P07LogY q11EdgeS003G018082P07LogH0 q11EdgeS003G018082P07LogP6 q11EdgeS003G018082P07LogPositive
    q11EdgeS003G018082P07LogDown_exact q11EdgeS003G018082P07LogUp_exact q11EdgeS003G018082P07LogY_exact q11EdgeS003G018082P07LogH0_exact q11EdgeS003G018082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P07LogDown = N3.frac (890738695161) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P07LogUp = N3.frac (445369347581) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082P07LogY = N3.frac (-208772932615) (1990250322937) := rfl
  have hBridge7 : q11EdgeS003G018082P07LogH0 = N3.frac (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332) (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357) := rfl
  have hBridge8 : q11EdgeS003G018082P07LogP6 = N3.frac (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625) (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (890738695161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890738695160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1990250322937 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990250322936 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-208772932615 : Int) * 1 < (0 : Int) * 1990250322937 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208772932614 rfl
  have hBridge16 : q11EdgeS003G018082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082P07LogY) = N3.frac (208772932615) (1990250322937) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-208772932615) (1990250322937))
  have hInt18 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-208772932615 : Int) * (678282855499178980422538236036090986008763086355481582345965715280317023235056524934422821144621668905930406217100978628454332 : Int) * (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) = (-141607100885039875467578979379223788130016403627192382326987873893317901727689845185850322932744296852166649471042399671848851376240838180 : Int) * 1990250322937 * 675787672431116720701534381285233713228910608072545615797528361405536447258913403015761162193946205939469004482761442381088357 := rfl
  have hBridge22 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0) = N3.frac (-141607100885039875467578979379223788130016403627192382326987873893317901727689845185850322932744296852166649471042399671848851376240838180) (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141607100885039875467578979379223788130016403627192382326987873893317901727689845185850322932744296852166649471042399671848851376240838180 : Int) * (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) = (-283214201770079750935157958758447576260032807254384764653975747786635803455379690371700645865488593704333298942084799343697702752481676360 : Int) * 1 * 1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) = N3.frac (-283214201770079750935157958758447576260032807254384764653975747786635803455379690371700645865488593704333298942084799343697702752481676360) (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7687765715987139522269962619349049459930978248327022817613096663171504741784792408385583665806313700941088187107518136099204389744149978976876840237004480099097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208772932615 : Int) * (6856307719891943583466566410920597579131499111213283026436930288219169097340479094521151215136501239022645654599287473716490801025390625 : Int) * (7687765715987139522269962619349049459930978248327022817613096663171504741784792408385583665806313700941088187107518136099204389744149978976876840237004480099097 : Int) = (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * 1990250322937 * 3862712959966941022196171201800834098216313062502465193947742406868189973617448510633143568632497966319855514469206310743437265263534654725178267681 := rfl
  have hBridge32 : ((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) = N3.frac (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375) (7687765715987139522269962619349049459930978248327022817613096663171504741784792408385583665806313700941088187107518136099204389744149978976876840237004480099097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1990250322937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-208772932615 : Int) * (-208772932615 : Int) * (3961096347950832788305969 : Int) = (43586137392667330738225 : Int) * 1990250322937 * 1990250322937 := rfl
  have hBridge37 : (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) = N3.frac (43586137392667330738225) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082P07LogY ^ 2) = (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogY) := pow_two q11EdgeS003G018082P07LogY
  have hBridge39 : (q11EdgeS003G018082P07LogY ^ 2) = N3.frac (43586137392667330738225) (3961096347950832788305969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3961096347950832788305969 - (43586137392667330738225 : Int) * 1) * (3961096347950832788305969 : Int) = (3917510210558165457567744 : Int) * 1 * 3961096347950832788305969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2)) = N3.frac (3917510210558165457567744) (3961096347950832788305969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7687765715987139522269962619349049459930978248327022817613096663171504741784792408385583665806313700941088187107518136099204389744149978976876840237004480099097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3961096347950832788305969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7603172971124218509098046517099125175253112573999580081598793501344236289904725879675491435368647900399696343139486082299010636773760623725737548705800935964672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3917510210558165457567744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * 3961096347950832788305969 * (7603172971124218509098046517099125175253112573999580081598793501344236289904725879675491435368647900399696343139486082299010636773760623725737548705800935964672 : Int) = (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * 7687765715987139522269962619349049459930978248327022817613096663171504741784792408385583665806313700941088187107518136099204389744149978976876840237004480099097 * (3917510210558165457567744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))) = N3.frac (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375) (7603172971124218509098046517099125175253112573999580081598793501344236289904725879675491435368647900399696343139486082299010636773760623725737548705800935964672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7603172971124218509098046517099125175253112573999580081598793501344236289904725879675491435368647900399696343139486082299010636773760623725737548705800935964672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * (3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 : Int) = (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * 1 * 7603172971124218509098046517099125175253112573999580081598793501344236289904725879675491435368647900399696343139486082299010636773760623725737548705800935964672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2)))) = N3.frac (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375) (3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G018082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G018082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((445369347581 : Int) * 1099511627776 - (890738695161 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G018082P07LogUp - q11EdgeS003G018082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (890738695161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (890738695161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (890738695161 : Int) = (1 : Int) * 1099511627776 * (890738695161 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082P07LogUp - q11EdgeS003G018082P07LogDown) / q11EdgeS003G018082P07LogDown) = N3.frac (1) (890738695161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (41817451341183201800039255844045188463892119156997690448793364257393299594475992338215202894527563452198329887267173452644558502255683430491556517881905147805696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-283214201770079750935157958758447576260032807254384764653975747786635803455379690371700645865488593704333298942084799343697702752481676360 : Int) * 3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 - (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * 1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509) * (41817451341183201800039255844045188463892119156997690448793364257393299594475992338215202894527563452198329887267173452644558502255683430491556517881905147805696 : Int) = (-8805512120725014425557728392471459150460097567258253413716098105404232102298885427296540220390515484688643645331959766138015005213360528388173335662003981929965 : Int) * 1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 * 3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) = N3.frac (-8805512120725014425557728392471459150460097567258253413716098105404232102298885427296540220390515484688643645331959766138015005213360528388173335662003981929965) (41817451341183201800039255844045188463892119156997690448793364257393299594475992338215202894527563452198329887267173452644558502255683430491556517881905147805696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41817451341183201800039255844045188463892119156997690448793364257393299594475992338215202894527563452198329887267173452644558502255683430491556517881905147805696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19940114660827256107349040910742372734018382624148221229931528214165353581655498665912248084319860197161831802018725134203223467948762622113970049801781248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8805512120725014425557728392471459150460097567258253413716098105404232102298885427296540220390515484688643645331959766138015005213360528388173335662003981929965 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 41817451341183201800039255844045188463892119156997690448793364257393299594475992338215202894527563452198329887267173452644558502255683430491556517881905147805696) * (19940114660827256107349040910742372734018382624148221229931528214165353581655498665912248084319860197161831802018725134203223467948762622113970049801781248000000000000000000000 : Int) = (9622638881024754283799922586408956290338308907500660219598227363312107851939092545952975298347060991660768532759329765658321585873725694607110895849157701068097515960114271791 : Int) * 41817451341183201800039255844045188463892119156997690448793364257393299594475992338215202894527563452198329887267173452644558502255683430491556517881905147805696 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogK : Rat) * L2.lo)) = N3.frac (9622638881024754283799922586408956290338308907500660219598227363312107851939092545952975298347060991660768532759329765658321585873725694607110895849157701068097515960114271791) (19940114660827256107349040910742372734018382624148221229931528214165353581655498665912248084319860197161831802018725134203223467948762622113970049801781248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5973921620169028828577036549149312637698874165285384349827623465341899942067998905459314699218223350314047126752453350377794071750811918641650931125986449686528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-283214201770079750935157958758447576260032807254384764653975747786635803455379690371700645865488593704333298942084799343697702752481676360 : Int) * 3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 + (1431411469592705032832447097412548318503552594169263128171240510609833118310354217712280518329918141201338809706679608577226517616741249857177734375 : Int) * 1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509) * (5973921620169028828577036549149312637698874165285384349827623465341899942067998905459314699218223350314047126752453350377794071750811918641650931125986449686528 : Int) = (-1257930302956217624746669840249877902045288786321596465234910616654923544437924156956244632514406473326483635175075758903495436260665935000086432595020867396245 : Int) * 1344986633292873625263769235544344886863358986721088950964694350093785361376776068803836282757363871797434093646117861348493020740780744509 * 3801586485562109254549023258549562587626556286999790040799396750672118144952362939837745717684323950199848171569743041149505318386880311862868774352900467982336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) = N3.frac (-1257930302956217624746669840249877902045288786321596465234910616654923544437924156956244632514406473326483635175075758903495436260665935000086432595020867396245) (5973921620169028828577036549149312637698874165285384349827623465341899942067998905459314699218223350314047126752453350377794071750811918641650931125986449686528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5973921620169028828577036549149312637698874165285384349827623465341899942067998905459314699218223350314047126752453350377794071750811918641650931125986449686528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (890738695161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13939150447061067266679751948015062821297373052332563482931121419131099864825330779405067631509187817399443295755724484214852834085227810163852172627301715935232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1257930302956217624746669840249877902045288786321596465234910616654923544437924156956244632514406473326483635175075758903495436260665935000086432595020867396245 : Int) * 890738695161 + (1 : Int) * 5973921620169028828577036549149312637698874165285384349827623465341899942067998905459314699218223350314047126752453350377794071750811918641650931125986449686528) * (13939150447061067266679751948015062821297373052332563482931121419131099864825330779405067631509187817399443295755724484214852834085227810163852172627301715935232 : Int) = (-2935170706882192146181289844449139177264080249523019536358910566042626055218881992041301608609238932952398766177497082528844671183517558009309917687427444412593 : Int) * 5973921620169028828577036549149312637698874165285384349827623465341899942067998905459314699218223350314047126752453350377794071750811918641650931125986449686528 * 890738695161 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogUp - q11EdgeS003G018082P07LogDown) / q11EdgeS003G018082P07LogDown)) = N3.frac (-2935170706882192146181289844449139177264080249523019536358910566042626055218881992041301608609238932952398766177497082528844671183517558009309917687427444412593) (13939150447061067266679751948015062821297373052332563482931121419131099864825330779405067631509187817399443295755724484214852834085227810163852172627301715935232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13939150447061067266679751948015062821297373052332563482931121419131099864825330779405067631509187817399443295755724484214852834085227810163852172627301715935232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6646704886942418702449680303580790911339460874716073743310509404721784527218499555304082694773286732387277267339575044734407822649587540704656683267260416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2935170706882192146181289844449139177264080249523019536358910566042626055218881992041301608609238932952398766177497082528844671183517558009309917687427444412593 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13939150447061067266679751948015062821297373052332563482931121419131099864825330779405067631509187817399443295755724484214852834085227810163852172627301715935232) * (6646704886942418702449680303580790911339460874716073743310509404721784527218499555304082694773286732387277267339575044734407822649587540704656683267260416000000000000000000000 : Int) = (3207546293687385476880908260726601334041509831192662648193696377731651502132543663400078256453897210908417161259220444156894644420676329248679474282873487986412111649301444763 : Int) * 13939150447061067266679751948015062821297373052332563482931121419131099864825330779405067631509187817399443295755724484214852834085227810163852172627301715935232 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogUp - q11EdgeS003G018082P07LogDown) / q11EdgeS003G018082P07LogDown)) + ((q11EdgeS003G018082P07LogK : Rat) * L2.hi)) = N3.frac (3207546293687385476880908260726601334041509831192662648193696377731651502132543663400078256453897210908417161259220444156894644420676329248679474282873487986412111649301444763) (6646704886942418702449680303580790911339460874716073743310509404721784527218499555304082694773286732387277267339575044734407822649587540704656683267260416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19940114660827256107349040910742372734018382624148221229931528214165353581655498665912248084319860197161831802018725134203223467948762622113970049801781248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (530598921798 : Int) * 19940114660827256107349040910742372734018382624148221229931528214165353581655498665912248084319860197161831802018725134203223467948762622113970049801781248000000000000000000000 ≤ (9622638881024754283799922586408956290338308907500660219598227363312107851939092545952975298347060991660768532759329765658321585873725694607110895849157701068097515960114271791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12720224241070298396004616792721232332307071103894269156887206101377299197997701813487462354320717183606895474996567214434047665264945981563491851255069692807382467891288866816 rfl
  have hInt115 : (9622638881024754283799922586408956290338308907500660219598227363312107851939092545952975298347060991660768532759329765658321585873725694607110895849157701068097515960114271791 : Int) * 1099511627776 < ((530598921798 : Int)+1) * 19940114660827256107349040910742372734018382624148221229931528214165353581655498665912248084319860197161831802018725134203223467948762622113970049801781248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7219890419756957711344424118021140401711311520253952073044322112788054383657796852424785729999143013554936327022157919769175802683816640550478198546711555192617532108711133183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogK : Rat) * L2.lo))) = N3.frac (530598921798) 1099511627776 := root129_rdn_cert (530598921798 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6646704886942418702449680303580790911339460874716073743310509404721784527218499555304082694773286732387277267339575044734407822649587540704656683267260416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((530598921801 : Int)-1) * 6646704886942418702449680303580790911339460874716073743310509404721784527218499555304082694773286732387277267339575044734407822649587540704656683267260416000000000000000000000 < (3207546293687385476880908260726601334041509831192662648193696377731651502132543663400078256453897210908417161259220444156894644420676329248679474282873487986412111649301444763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4654696758954069214166108548236261329717878453239677667904402512450001590288529494664064217965678547749683237501380360957778970443639486469681085195292649484883584674680537087 rfl
  have hInt119 : (3207546293687385476880908260726601334041509831192662648193696377731651502132543663400078256453897210908417161259220444156894644420676329248679474282873487986412111649301444763 : Int) * 1099511627776 ≤ (530598921801 : Int) * 6646704886942418702449680303580790911339460874716073743310509404721784527218499555304082694773286732387277267339575044734407822649587540704656683267260416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1992008127988349488283571755344529581621582421476396075406106892271782936929970060640018476807608184637594029838194683776628852205948054234975598071967766515116415325319462912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogUp - q11EdgeS003G018082P07LogDown) / q11EdgeS003G018082P07LogDown)) + ((q11EdgeS003G018082P07LogK : Rat) * L2.hi))) = N3.frac (530598921801) 1099511627776 := root129_rup_cert (530598921801 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082P07LogPositive.lo = N3.frac (265299460899) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G018082P07LogPositive.hi = N3.frac (530598921801) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (530598921798 : Int) * 549755813888 = (265299460899 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogK : Rat) * L2.lo))) = q11EdgeS003G018082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (530598921801 : Int) * 1099511627776 = (530598921801 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082P07LogY * q11EdgeS003G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P07LogY) * q11EdgeS003G018082P07LogP6) / ((1 : Rat) - (q11EdgeS003G018082P07LogY ^ 2))))) + ((q11EdgeS003G018082P07LogUp - q11EdgeS003G018082P07LogDown) / q11EdgeS003G018082P07LogDown)) + ((q11EdgeS003G018082P07LogK : Rat) * L2.hi))) = q11EdgeS003G018082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082P07LogValue : QI := ⟨((265299460899 : Rat) / 549755813888), ((530598921801 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P07LogValue_exact : logI q11EdgeS003G018082P07LogArgument = q11EdgeS003G018082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P07LogArgument q11EdgeS003G018082P07LogK q11EdgeS003G018082P07LogPositive q11EdgeS003G018082P07LogValue q11EdgeS003G018082P07LogK_exact q11EdgeS003G018082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P07LogArgument = N3.frac (654861633148996161666045022918943317324009) (404174638501327552523232148308509062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (404174638501327552523232148308509062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404174638501327552523232148308509062890624 rfl
  have hInt7 : (0 : Int) * 404174638501327552523232148308509062890625 < (654861633148996161666045022918943317324009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654861633148996161666045022918943317324008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P07LogPositive.lo = N3.frac (265299460899) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G018082P07LogPositive.hi = N3.frac (530598921801) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082P07LogValue.lo = N3.frac (265299460899) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G018082P07LogValue.hi = N3.frac (530598921801) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265299460899 : Int) * 549755813888 = (265299460899 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G018082P07LogPositive.lo = q11EdgeS003G018082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530598921801 : Int) * 1099511627776 = (530598921801 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082P07LogPositive.hi = q11EdgeS003G018082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P07AtanMagnitude : Rat := ((787170033969606289747 : Rat) / 187683165918750000000)
def q11EdgeS003G018082P07AtanReduced : Rat := ((187683165918750000000 : Rat) / 787170033969606289747)
def q11EdgeS003G018082P07AtanRatio : Rat := ((-2143374723212134691 : Rat) / 196256664811598538764)
def q11EdgeS003G018082P07AtanDown : Rat := ((-3002019617 : Rat) / 274877906944)
def q11EdgeS003G018082P07AtanUp : Rat := ((-12008078467 : Rat) / 1099511627776)
def q11EdgeS003G018082P07AtanIndex : Nat := 1
theorem q11EdgeS003G018082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P07AtanArgument = q11EdgeS003G018082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P07AtanArgument = N3.frac (787170033969606289747) (187683165918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (187683165918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187683165918749999999 rfl
  have hInt5 : (0 : Int) * 187683165918750000000 ≤ (787170033969606289747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787170033969606289747 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P07AtanMagnitude = N3.frac (787170033969606289747) (187683165918750000000) := rfl
  have hInt8 : (187683165918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187683165918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (787170033969606289747 : Int) * 187683165918750000000 = (787170033969606289747 : Int) * 187683165918750000000 := rfl
  have hBridge11 : q11EdgeS003G018082P07AtanArgument = q11EdgeS003G018082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P07AtanMagnitude = q11EdgeS003G018082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P07AtanMagnitude = N3.frac (787170033969606289747) (187683165918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (187683165918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187683165918749999999 rfl
  have hInt5 : (1 : Int) * 187683165918750000000 < (787170033969606289747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599486868050856289746 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (187683165918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 187683165918750000000 * (787170033969606289747 : Int) = (187683165918750000000 : Int) * 1 * (787170033969606289747 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P07AtanMagnitude) = N3.frac (187683165918750000000) (787170033969606289747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P07AtanReduced = N3.frac (187683165918750000000) (787170033969606289747) := rfl
  have hInt14 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (187683165918750000000 : Int) * 787170033969606289747 = (187683165918750000000 : Int) * 787170033969606289747 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P07AtanMagnitude) = q11EdgeS003G018082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P07AtanIndex_exact : atIdx q11EdgeS003G018082P07AtanReduced = q11EdgeS003G018082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P07AtanReduced = N3.frac (187683165918750000000) (787170033969606289747) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (787170033969606289747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787170033969606289746 rfl
  have hInt12 : (1 : Int) * 787170033969606289747 ≤ (187683165918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714295293380393710253 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (787170033969606289747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787170033969606289746 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (187683165918750000000 : Int) * 8 < (3 : Int) * 787170033969606289747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860044774558818869240 rfl
  have hBridge25 : q11EdgeS003G018082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P07AtanIndex]
theorem q11EdgeS003G018082P07AtanRatio_exact : (q11EdgeS003G018082P07AtanReduced - (q11EdgeS003G018082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P07AtanReduced * ((q11EdgeS003G018082P07AtanIndex : Rat) / 4)) = q11EdgeS003G018082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P07AtanReduced = N3.frac (187683165918750000000) (787170033969606289747) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3148680135878425158988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((187683165918750000000 : Int) * 4 - (1 : Int) * 787170033969606289747) * (3148680135878425158988 : Int) = (-36437370294606289747 : Int) * 787170033969606289747 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P07AtanReduced - ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-36437370294606289747) (3148680135878425158988) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187683165918750000000 : Int) * (1 : Int) * (787170033969606289747 : Int) = (46920791479687500000 : Int) * 787170033969606289747 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P07AtanReduced * ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (46920791479687500000) (787170033969606289747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 787170033969606289747 + (46920791479687500000 : Int) * 1) * (787170033969606289747 : Int) = (834090825449293789747 : Int) * 1 * 787170033969606289747 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P07AtanReduced * ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (834090825449293789747) (787170033969606289747) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3148680135878425158988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (787170033969606289747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196256664811598538764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (834090825449293789747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-36437370294606289747 : Int) * 787170033969606289747 * (196256664811598538764 : Int) = (-2143374723212134691 : Int) * 3148680135878425158988 * (834090825449293789747 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P07AtanReduced - ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P07AtanReduced * ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2143374723212134691) (196256664811598538764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P07AtanRatio = N3.frac (-2143374723212134691) (196256664811598538764) := rfl
  have hInt35 : (196256664811598538764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (196256664811598538764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2143374723212134691 : Int) * 196256664811598538764 = (-2143374723212134691 : Int) * 196256664811598538764 := rfl
  have hBridge38 : ((q11EdgeS003G018082P07AtanReduced - ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P07AtanReduced * ((q11EdgeS003G018082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P07AtanDown_exact : rdn q11EdgeS003G018082P07AtanRatio = q11EdgeS003G018082P07AtanDown := by
  have hBridge1 : q11EdgeS003G018082P07AtanRatio = N3.frac (-2143374723212134691) (196256664811598538764) := rfl
  have hInt2 : 0 < (196256664811598538764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12008078468 : Int) * 196256664811598538764 ≤ (-2143374723212134691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72742024535082956336 rfl
  have hInt4 : (-2143374723212134691 : Int) * 1099511627776 < ((-12008078468 : Int)+1) * 196256664811598538764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123514640276515582427 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P07AtanRatio) = N3.frac (-12008078468) 1099511627776 := root129_rdn_cert (-12008078468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12008078468 : Int) * 274877906944 = (-3002019617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P07AtanRatio) = q11EdgeS003G018082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P07AtanUp_exact : rup q11EdgeS003G018082P07AtanRatio = q11EdgeS003G018082P07AtanUp := by
  have hBridge1 : q11EdgeS003G018082P07AtanRatio = N3.frac (-2143374723212134691) (196256664811598538764) := rfl
  have hInt2 : 0 < (196256664811598538764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12008078467 : Int)-1) * 196256664811598538764 < (-2143374723212134691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72742024535082956335 rfl
  have hInt4 : (-2143374723212134691 : Int) * 1099511627776 ≤ (-12008078467 : Int) * 196256664811598538764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123514640276515582428 rfl
  have hBridge5 : (rup q11EdgeS003G018082P07AtanRatio) = N3.frac (-12008078467) 1099511627776 := root129_rup_cert (-12008078467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P07AtanUp = N3.frac (-12008078467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12008078467 : Int) * 1099511627776 = (-12008078467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P07AtanRatio) = q11EdgeS003G018082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P07AtanH0 : Rat := ((8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G018082P07AtanH1 : Rat := ((37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G018082P07AtanH2 : Rat := ((298906423198323290455380079238210792651459829238699704993546566649938053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G018082P07AtanH3 : Rat := ((565137659304771744744744317425661564837834640319 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G018082P07AtanH4 : Rat := ((831055391889029882170295 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G018082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P07AtanP1 : Rat := ((9012121780852826689 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G018082P07AtanP2 : Rat := ((81218338992921924357731686201470702721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G018082P07AtanP3 : Rat := ((731949561842800107473239439797912353517416609712053720769 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G018082P07AtanP4 : Rat := ((6596418588769181906087317876703011667212438259282214776566679266893556803841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G018082P07AtanP5 : Rat := ((59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G018082P07AtanP6 : Rat := ((535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G018082P07AtanH6_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 6 0 = q11EdgeS003G018082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P07AtanH5_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 5 1 = q11EdgeS003G018082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9012121780852826689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH6)) = q11EdgeS003G018082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P07AtanDown ^ 2) 5 0 q11EdgeS003G018082P07AtanH6 q11EdgeS003G018082P07AtanH5 q11EdgeS003G018082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0bc2f5a565e90e86 : q11EdgeS003G018082P07AtanH4 = N3.frac (831055391889029882170295) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanH4_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 4 2 = q11EdgeS003G018082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH4 = N3.frac (831055391889029882170295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0bc2f5a565e90e86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9012121780852826689 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-9012121780852826689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH5) = N3.frac (-9012121780852826689) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-9012121780852826689 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831055391889029882170295 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH5)) = N3.frac (831055391889029882170295) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831055391889029882170295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831055391889029882170295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH5)) = q11EdgeS003G018082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P07AtanDown ^ 2) 4 1 q11EdgeS003G018082P07AtanH5 q11EdgeS003G018082P07AtanH4 q11EdgeS003G018082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9abc1b5cf214e8b0 : q11EdgeS003G018082P07AtanH3 = N3.frac (565137659304771744744744317425661564837834640319) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanH3_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 3 3 = q11EdgeS003G018082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH3 = N3.frac (565137659304771744744744317425661564837834640319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9abc1b5cf214e8b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P07AtanH4 = N3.frac (831055391889029882170295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0bc2f5a565e90e86
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9012121780852826689 : Int) * (831055391889029882170295 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-7489572398338307762418068048358452819003255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH4) = N3.frac (-7489572398338307762418068048358452819003255) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-7489572398338307762418068048358452819003255 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565137659304771744744744317425661564837834640319 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH4)) = N3.frac (565137659304771744744744317425661564837834640319) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565137659304771744744744317425661564837834640319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565137659304771744744744317425661564837834640319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH4)) = q11EdgeS003G018082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P07AtanDown ^ 2) 3 2 q11EdgeS003G018082P07AtanH4 q11EdgeS003G018082P07AtanH3 q11EdgeS003G018082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac4fe1d3a0104cae : q11EdgeS003G018082P07AtanH2 = N3.frac (298906423198323290455380079238210792651459829238699704993546566649938053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanH2_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 2 4 = q11EdgeS003G018082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH2 = N3.frac (298906423198323290455380079238210792651459829238699704993546566649938053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ac4fe1d3a0104cae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P07AtanH3 = N3.frac (565137659304771744744744317425661564837834640319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9abc1b5cf214e8b0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9012121780852826689 : Int) * (565137659304771744744744317425661564837834640319 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-5093089408600717577556809332574451565765623686032535386052758673791 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH3) = N3.frac (-5093089408600717577556809332574451565765623686032535386052758673791) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-5093089408600717577556809332574451565765623686032535386052758673791 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298906423198323290455380079238210792651459829238699704993546566649938053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH3)) = N3.frac (298906423198323290455380079238210792651459829238699704993546566649938053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298906423198323290455380079238210792651459829238699704993546566649938053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298906423198323290455380079238210792651459829238699704993546566649938053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH3)) = q11EdgeS003G018082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P07AtanDown ^ 2) 2 3 q11EdgeS003G018082P07AtanH3 q11EdgeS003G018082P07AtanH2 q11EdgeS003G018082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33eb2f1f1a4c331a : q11EdgeS003G018082P07AtanH1 = N3.frac (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanH1_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 1 5 = q11EdgeS003G018082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH1 = N3.frac (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33eb2f1f1a4c331a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P07AtanH2 = N3.frac (298906423198323290455380079238210792651459829238699704993546566649938053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ac4fe1d3a0104cae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9012121780852826689 : Int) * (298906423198323290455380079238210792651459829238699704993546566649938053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-2693781086942421960611255772431452387898566028458176447438061432825051447895478831795096517 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH2) = N3.frac (-2693781086942421960611255772431452387898566028458176447438061432825051447895478831795096517) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-2693781086942421960611255772431452387898566028458176447438061432825051447895478831795096517 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH2)) = N3.frac (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH2)) = q11EdgeS003G018082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P07AtanDown ^ 2) 1 4 q11EdgeS003G018082P07AtanH2 q11EdgeS003G018082P07AtanH1 q11EdgeS003G018082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad88e767ff380c3d : q11EdgeS003G018082P07AtanH0 = N3.frac (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanH0_exact : hsum (-q11EdgeS003G018082P07AtanDown ^ 2) 0 6 = q11EdgeS003G018082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge8 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (-9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P07AtanH0 = N3.frac (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ad88e767ff380c3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P07AtanH1 = N3.frac (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33eb2f1f1a4c331a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9012121780852826689 : Int) * (37641731061574360452280265066032876963843237348918043735308437442636141368178566851437388411963 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-339231864369018687791036544417578749638219096644112562205284637065688957337288069125784569542447867704321373280507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH1) = N3.frac (-339231864369018687791036544417578749638219096644112562205284637065688957337288069125784569542447867704321373280507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-339231864369018687791036544417578749638219096644112562205284637065688957337288069125784569542447867704321373280507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH1)) = N3.frac (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P07AtanDown ^ 2)) * q11EdgeS003G018082P07AtanH1)) = q11EdgeS003G018082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P07AtanDown ^ 2) 0 5 q11EdgeS003G018082P07AtanH1 q11EdgeS003G018082P07AtanH0 q11EdgeS003G018082P07AtanH1_exact hBridge33
theorem q11EdgeS003G018082P07AtanP0_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58542af49872fba3 : q11EdgeS003G018082P07AtanP1 = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanP1_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP1 = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_58542af49872fba3
  have hBridge2 : q11EdgeS003G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge10 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9012121780852826689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07AtanP0 * (q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9012121780852826689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (9012121780852826689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P07AtanP0 * (q11EdgeS003G018082P07AtanDown ^ 2)) = q11EdgeS003G018082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07AtanDown ^ 2) 0 q11EdgeS003G018082P07AtanP0 q11EdgeS003G018082P07AtanP1 q11EdgeS003G018082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f4bc299e339356e : q11EdgeS003G018082P07AtanP2 = N3.frac (81218338992921924357731686201470702721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanP2_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP2 = N3.frac (81218338992921924357731686201470702721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f4bc299e339356e
  have hBridge2 : q11EdgeS003G018082P07AtanP1 = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_58542af49872fba3
  have hBridge3 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge10 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9012121780852826689 : Int) * (9012121780852826689 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (81218338992921924357731686201470702721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07AtanP1 * (q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (81218338992921924357731686201470702721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81218338992921924357731686201470702721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (81218338992921924357731686201470702721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P07AtanP1 * (q11EdgeS003G018082P07AtanDown ^ 2)) = q11EdgeS003G018082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07AtanDown ^ 2) 1 q11EdgeS003G018082P07AtanP1 q11EdgeS003G018082P07AtanP2 q11EdgeS003G018082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d479adbb22285f2 : q11EdgeS003G018082P07AtanP3 = N3.frac (731949561842800107473239439797912353517416609712053720769) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanP3_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP3 = N3.frac (731949561842800107473239439797912353517416609712053720769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d479adbb22285f2
  have hBridge2 : q11EdgeS003G018082P07AtanP2 = N3.frac (81218338992921924357731686201470702721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f4bc299e339356e
  have hBridge3 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge10 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81218338992921924357731686201470702721 : Int) * (9012121780852826689 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (731949561842800107473239439797912353517416609712053720769 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07AtanP2 * (q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (731949561842800107473239439797912353517416609712053720769) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (731949561842800107473239439797912353517416609712053720769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (731949561842800107473239439797912353517416609712053720769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P07AtanP2 * (q11EdgeS003G018082P07AtanDown ^ 2)) = q11EdgeS003G018082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07AtanDown ^ 2) 2 q11EdgeS003G018082P07AtanP2 q11EdgeS003G018082P07AtanP3 q11EdgeS003G018082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aad2af9c0c140ac0 : q11EdgeS003G018082P07AtanP4 = N3.frac (6596418588769181906087317876703011667212438259282214776566679266893556803841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanP4_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP4 = N3.frac (6596418588769181906087317876703011667212438259282214776566679266893556803841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aad2af9c0c140ac0
  have hBridge2 : q11EdgeS003G018082P07AtanP3 = N3.frac (731949561842800107473239439797912353517416609712053720769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d479adbb22285f2
  have hBridge3 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge10 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (731949561842800107473239439797912353517416609712053720769 : Int) * (9012121780852826689 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6596418588769181906087317876703011667212438259282214776566679266893556803841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07AtanP3 * (q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (6596418588769181906087317876703011667212438259282214776566679266893556803841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6596418588769181906087317876703011667212438259282214776566679266893556803841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6596418588769181906087317876703011667212438259282214776566679266893556803841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P07AtanP3 * (q11EdgeS003G018082P07AtanDown ^ 2)) = q11EdgeS003G018082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07AtanDown ^ 2) 3 q11EdgeS003G018082P07AtanP3 q11EdgeS003G018082P07AtanP4 q11EdgeS003G018082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d6926373f107829 : q11EdgeS003G018082P07AtanP5 = N3.frac (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanP5_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP5 = N3.frac (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3d6926373f107829
  have hBridge2 : q11EdgeS003G018082P07AtanP4 = N3.frac (6596418588769181906087317876703011667212438259282214776566679266893556803841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aad2af9c0c140ac0
  have hBridge3 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge10 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6596418588769181906087317876703011667212438259282214776566679266893556803841 : Int) * (9012121780852826689 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07AtanP4 * (q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P07AtanP4 * (q11EdgeS003G018082P07AtanDown ^ 2)) = q11EdgeS003G018082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07AtanDown ^ 2) 4 q11EdgeS003G018082P07AtanP4 q11EdgeS003G018082P07AtanP5 q11EdgeS003G018082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc3518002d6a2153 : q11EdgeS003G018082P07AtanP6 = N3.frac (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanP6_exact : (q11EdgeS003G018082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P07AtanP6 = N3.frac (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cc3518002d6a2153
  have hBridge2 : q11EdgeS003G018082P07AtanP5 = N3.frac (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3d6926373f107829
  have hBridge3 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3002019617 : Int) * (-3002019617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9012121780852826689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P07AtanDown ^ 2) = (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanDown) := pow_two q11EdgeS003G018082P07AtanDown
  have hBridge10 : (q11EdgeS003G018082P07AtanDown ^ 2) = N3.frac (9012121780852826689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59447727639469209472949506008625722287358466399859688534814978587932092080472443121433142512449 : Int) * (9012121780852826689 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P07AtanP5 * (q11EdgeS003G018082P07AtanDown ^ 2)) = N3.frac (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P07AtanP5 * (q11EdgeS003G018082P07AtanDown ^ 2)) = q11EdgeS003G018082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P07AtanDown ^ 2) 5 q11EdgeS003G018082P07AtanP5 q11EdgeS003G018082P07AtanP6 q11EdgeS003G018082P07AtanP5_exact hBridge19
def q11EdgeS003G018082P07AtanSeries : QI := ⟨((-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753 : Rat) / (45045 * 2 ^ 494)), ((-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G018082P07AtanShifted : QI := ⟨((51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G018082P07AtanPositive : QI := ⟨((293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G018082P07AtanValue : QI := ⟨((367439884649 : Rat) / 274877906944), ((734879769299 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b89c62c7b563dc30 : q11EdgeS003G018082P07AtanSeries.lo = N3.frac (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d7d7ff7e3b3f79e : q11EdgeS003G018082P07AtanSeries.hi = N3.frac (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanSeries_exact : atser q11EdgeS003G018082P07AtanRatio = q11EdgeS003G018082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P07AtanRatio q11EdgeS003G018082P07AtanDown q11EdgeS003G018082P07AtanUp q11EdgeS003G018082P07AtanH0 q11EdgeS003G018082P07AtanP6 q11EdgeS003G018082P07AtanSeries
    q11EdgeS003G018082P07AtanDown_exact q11EdgeS003G018082P07AtanUp_exact q11EdgeS003G018082P07AtanH0_exact q11EdgeS003G018082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P07AtanDown = N3.frac (-3002019617) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G018082P07AtanUp = N3.frac (-12008078467) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P07AtanH0 = N3.frac (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ad88e767ff380c3d
  have hBridge7 : q11EdgeS003G018082P07AtanP6 = N3.frac (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cc3518002d6a2153
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3002019617 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3002019616 rfl
  have hBridge11 : q11EdgeS003G018082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3002019617 : Int) * (8532657735042310385721388585142933785912942816663529181465347005719898432182527384965276251253972095594481052777539333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-25615205905743804102938445229078961974242732589823149091210924516883346300659491334305470170088645080145231397372985414655095461 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanH0) = N3.frac (-25615205905743804102938445229078961974242732589823149091210924516883346300659491334305470170088645080145231397372985414655095461) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P07AtanDown) = N3.frac (3002019617) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3002019617) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3002019617 : Int) * (535750161081867059061892875572839701967656533888135115444532445040253971616143238790311243673278205902977021951361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) = N3.frac (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) / (13 : Rat)) = N3.frac (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-25615205905743804102938445229078961974242732589823149091210924516883346300659491334305470170088645080145231397372985414655095461 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanH0) - (((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) / (13 : Rat))) = N3.frac (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-25615205905743804102938445229078961974242732589823149091210924516883346300659491334305470170088645080145231397372985414655095461 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1608332493378674854289900029622204897703338414250406900111046075403816777453823196730429703042848312819302218598225341848737 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-25160593082786539661640900695207929291480530886408956502890022539235830689134677597398863051201947156135375162564514216313581822930060208927048417968343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanH0) + (((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) / (13 : Rat))) = N3.frac (-25160593082786539661640900695207929291480530886408956502890022539235830689134677597398863051201947156135375162564514216313581822930060208927048417968343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12008078467 : Int) * 274877906944 - (-3002019617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G018082P07AtanUp - q11EdgeS003G018082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-25160593082786539661640900695207929291480530886408956502890022539235830689134677597398863051201947156135375162564514216313581822930060208927048417968343 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanH0) + (((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P07AtanUp - q11EdgeS003G018082P07AtanDown)) = N3.frac (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P07AtanSeries.lo = N3.frac (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b89c62c7b563dc30
  have hBridge53 : q11EdgeS003G018082P07AtanSeries.hi = N3.frac (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d7d7ff7e3b3f79e
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanH0) - (((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) / (13 : Rat))) = q11EdgeS003G018082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P07AtanDown * q11EdgeS003G018082P07AtanH0) + (((-q11EdgeS003G018082P07AtanDown) * q11EdgeS003G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P07AtanUp - q11EdgeS003G018082P07AtanDown)) = q11EdgeS003G018082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fbdcd4f9d1223c18 : q11EdgeS003G018082P07AtanShifted.lo = N3.frac (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5975aae81534026f : q11EdgeS003G018082P07AtanShifted.hi = N3.frac (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanShifted_exact : atanS q11EdgeS003G018082P07AtanReduced = q11EdgeS003G018082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P07AtanReduced q11EdgeS003G018082P07AtanRatio q11EdgeS003G018082P07AtanIndex q11EdgeS003G018082P07AtanSeries q11EdgeS003G018082P07AtanShifted
    q11EdgeS003G018082P07AtanIndex_exact q11EdgeS003G018082P07AtanRatio_exact q11EdgeS003G018082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P07AtanSeries.lo = N3.frac (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b89c62c7b563dc30
  have hBridge9 : q11EdgeS003G018082P07AtanSeries.hi = N3.frac (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d7d7ff7e3b3f79e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-25160593082786539661640911840952108405697271115416161784769963623371041444454495366948165599652214911130128504442356303252389660694435094628667429715753 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P07AtanSeries.lo) = N3.frac (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-25160593080691150840143581502581094672196360374411530896991767049611528223720796206482510446003337499853680454680703158025309183889031976583947798479063 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P07AtanSeries.hi) = N3.frac (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P07AtanShifted.lo = N3.frac (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbdcd4f9d1223c18
  have hBridge21 : q11EdgeS003G018082P07AtanShifted.hi = N3.frac (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5975aae81534026f
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P07AtanSeries.lo) = q11EdgeS003G018082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P07AtanSeries.hi) = q11EdgeS003G018082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_037d011643214b78 : q11EdgeS003G018082P07AtanPositive.lo = N3.frac (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83dfea637e96e6c8 : q11EdgeS003G018082P07AtanPositive.hi = N3.frac (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P07AtanPositive_exact : atanP q11EdgeS003G018082P07AtanMagnitude = q11EdgeS003G018082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P07AtanMagnitude q11EdgeS003G018082P07AtanReduced q11EdgeS003G018082P07AtanShifted q11EdgeS003G018082P07AtanPositive
    q11EdgeS003G018082P07AtanReduced_exact q11EdgeS003G018082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P07AtanMagnitude = N3.frac (787170033969606289747) (187683165918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (187683165918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187683165918749999999 rfl
  have hInt7 : (1 : Int) * 187683165918750000000 < (787170033969606289747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599486868050856289746 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P07AtanShifted.lo = N3.frac (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbdcd4f9d1223c18
  have hBridge24 : q11EdgeS003G018082P07AtanShifted.hi = N3.frac (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5975aae81534026f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (51426584283949086216543561278010747473049794882738777211865764473517231805658645425360054531547340551926777445784819868936103773150994086310831385807367692515562593497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P07AtanShifted.hi) = N3.frac (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (51426584283749254365909449960732141326455588568634734585781374395555804008264389927872296992466325434503352609086069452281373137435572519419038315012178885474849809191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P07AtanShifted.lo) = N3.frac (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P07AtanPositive.lo = N3.frac (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_037d011643214b78
  have hBridge46 : q11EdgeS003G018082P07AtanPositive.hi = N3.frac (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83dfea637e96e6c8
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P07AtanShifted.hi) = q11EdgeS003G018082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P07AtanShifted.lo) = q11EdgeS003G018082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P07AtanValue_exact : atanI q11EdgeS003G018082P07AtanArgument = q11EdgeS003G018082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P07AtanArgument q11EdgeS003G018082P07AtanMagnitude q11EdgeS003G018082P07AtanPositive q11EdgeS003G018082P07AtanValue
    q11EdgeS003G018082P07AtanMagnitude_exact q11EdgeS003G018082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P07AtanArgument = N3.frac (787170033969606289747) (187683165918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (187683165918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187683165918749999999 rfl
  have hInt7 : (0 : Int) * 187683165918750000000 ≤ (787170033969606289747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787170033969606289747 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P07AtanPositive.lo = N3.frac (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_037d011643214b78
  have hBridge10 : q11EdgeS003G018082P07AtanPositive.hi = N3.frac (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83dfea637e96e6c8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1469759538596 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7823699858249718206589352258245138566961124483643274870581674761762868215955279429845924580046519343551107344363918010332919084546847289035054587317645503177601056768 rfl
  have hInt13 : (293704767938918178083638432979340985629293180464481026089942210202862585235868114029376147644366222095873024768090430566091811696551072326363115411721717945761445339943 : Int) * 1099511627776 < ((1469759538596 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211893743030787578766198221516806699311860130729393639958247583435619741120195255505027807314476911657846399081204459065175602891193060229124071940682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P07AtanPositive.lo) = N3.frac (1469759538596) 1099511627776 := root129_rdn_cert (1469759538596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1469759538598 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7823701549324069894514189926011875727817601723359878582434157217548102619099436391280906722297565095439983480591612885123374749473495198779846484381535917718963748863 rfl
  have hInt17 : (293704767939118009935371131511064778260751324647460327905420706556889197607406515817850818230127989887970818264261798137753529864394335778632451092395606290392953756889 : Int) * 1099511627776 ≤ (1469759538598 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211893741339713227078273383849039962151003653489677036246395100979834506717051098543592825172225865905957522944976764190385147226266412319379280043618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G018082P07AtanPositive.hi) = N3.frac (1469759538598) 1099511627776 := root129_rup_cert (1469759538598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P07AtanValue.lo = N3.frac (367439884649) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G018082P07AtanValue.hi = N3.frac (734879769299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1469759538596 : Int) * 274877906944 = (367439884649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P07AtanPositive.lo) = q11EdgeS003G018082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1469759538598 : Int) * 549755813888 = (734879769299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P07AtanPositive.hi) = q11EdgeS003G018082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P07 : EV := ⟨⟨((-599007958249 : Rat) / 1099511627776), ((-599007958245 : Rat) / 1099511627776)⟩, ⟨((265299460899 : Rat) / 1099511627776), ((530598921801 : Rat) / 2199023255552)⟩, ⟨((367439884649 : Rat) / 274877906944), ((734879769299 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G018082P07AtU_exact : edge q11EdgeS003G018082P07U q11EdgeS003G018082Y = q11EdgeS003G018082P07 := by
  refine q11Edge082_exact q11EdgeS003G018082P07U q11EdgeS003G018082Y q11EdgeS003G018082P07LogArgument q11EdgeS003G018082P07AtanArgument q11EdgeS003G018082P07LogValue q11EdgeS003G018082P07AtanValue q11EdgeS003G018082P07
    q11EdgeS003G018082P07LogArgument_exact q11EdgeS003G018082P07AtanArgument_exact q11EdgeS003G018082P07LogValue_exact q11EdgeS003G018082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P07U = N3.frac (787170033969606289747) (635747307112918530625) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (635747307112918530625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635747307112918530624 rfl
  have hInt18 : (0 : Int) * 635747307112918530625 ≤ (787170033969606289747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787170033969606289747 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P07LogValue.lo = N3.frac (265299460899) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G018082P07LogValue.hi = N3.frac (530598921801) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (265299460899 : Int) * (1099511627776 : Int) = (265299460899 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) = N3.frac (265299460899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530598921801 : Int) * (2199023255552 : Int) = (530598921801 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) = N3.frac (530598921801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P07AtanValue.lo = N3.frac (367439884649) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G018082P07AtanValue.hi = N3.frac (734879769299) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((265299460899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-834212166877 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) - (1 : Rat)) = N3.frac (-834212166877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (699011556497933636645567856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (787170033969606289747 : Int) * (-834212166877 : Int) * (699011556497933636645567856640000 : Int) = (-656666819738426960928413178110119 : Int) * 635747307112918530625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) - (1 : Rat))) = N3.frac (-656666819738426960928413178110119) (699011556497933636645567856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (367439884649 : Int) * (2184411114056042614517399552 : Int) = (862028510446807851328359375 : Int) * 1017195691380669649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.lo) = N3.frac (862028510446807851328359375) (2184411114056042614517399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (699011556497933636645567856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (699011556497933636645567856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-656666819738426960928413178110119 : Int) * 2184411114056042614517399552 + (862028510446807851328359375 : Int) * 699011556497933636645567856640000) * (699011556497933636645567856640000 : Int) = (-380817696395448448503338178110119 : Int) * 699011556497933636645567856640000 * 2184411114056042614517399552 := rfl
  have hBridge57 : ((q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.lo)) = N3.frac (-380817696395448448503338178110119) (699011556497933636645567856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530598921801 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1668424333751 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1668424333751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (635747307112918530625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1398023112995867273291135713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (787170033969606289747 : Int) * (-1668424333751 : Int) * (1398023112995867273291135713280000 : Int) = (-1313333639474492411754917537350997 : Int) * 635747307112918530625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1313333639474492411754917537350997) (1398023112995867273291135713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (734879769299 : Int) * (4368822228112085229034799104 : Int) = (1724057020895961742230703125 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.hi) = N3.frac (1724057020895961742230703125) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1398023112995867273291135713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1398023112995867273291135713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1313333639474492411754917537350997 : Int) * 4368822228112085229034799104 + (1724057020895961742230703125 : Int) * 1398023112995867273291135713280000) * (1398023112995867273291135713280000 : Int) = (-761635392787784654241092537350997 : Int) * 1398023112995867273291135713280000 * 4368822228112085229034799104 := rfl
  have hBridge77 : ((q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.hi)) = N3.frac (-761635392787784654241092537350997) (1398023112995867273291135713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (699011556497933636645567856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-599007958249 : Int) * 699011556497933636645567856640000 ≤ (-380817696395448448503338178110119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616645063161975897446384356294656 rfl
  have hInt80 : (-380817696395448448503338178110119 : Int) * 1099511627776 < ((-599007958249 : Int)+1) * 699011556497933636645567856640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82366493335957739199183500345343 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.lo))) = N3.frac (-599007958249) 1099511627776 := root129_rdn_cert (-599007958249 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1398023112995867273291135713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-599007958245 : Int)-1) * 1398023112995867273291135713280000 < (-761635392787784654241092537350997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461167896557494650904877180387327 rfl
  have hInt84 : (-761635392787784654241092537350997 : Int) * 1099511627776 ≤ (-599007958245 : Int) * 1398023112995867273291135713280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 936855216438372622386258532892672 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.hi))) = N3.frac (-599007958245) 1099511627776 := root129_rup_cert (-599007958245 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P07.g.lo = N3.frac (-599007958249) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-599007958249 : Int) * 1099511627776 = (-599007958249 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.lo))) = q11EdgeS003G018082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P07.g.hi = N3.frac (-599007958245) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-599007958245 : Int) * 1099511627776 = (-599007958245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P07AtanValue.hi))) = q11EdgeS003G018082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P07.l.lo = N3.frac (265299460899) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265299460899 : Int) * 1099511627776 = (265299460899 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.lo) = q11EdgeS003G018082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P07.l.hi = N3.frac (530598921801) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530598921801 : Int) * 2199023255552 = (530598921801 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P07LogValue.hi) = q11EdgeS003G018082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P07.a.lo = N3.frac (367439884649) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (367439884649 : Int) * 274877906944 = (367439884649 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G018082P07AtanValue.lo = q11EdgeS003G018082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P07.a.hi = N3.frac (734879769299) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (734879769299 : Int) * 549755813888 = (734879769299 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G018082P07AtanValue.hi = q11EdgeS003G018082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P07_exact : edge (q11EdgeS003G018082X - pinnedEdge 7) q11EdgeS003G018082Y = q11EdgeS003G018082P07 := by
  rw [q11EdgeS003G018082P07U_exact]
  exact q11EdgeS003G018082P07AtU_exact

end Li2Lean.P0.Q11Data
end
