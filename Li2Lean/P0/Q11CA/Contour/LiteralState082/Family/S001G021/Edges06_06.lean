/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082P06U : Rat := ((11230696029224937441 : Rat) / 8017826439554045000)
def q11EdgeS001G021082P06LogArgument : Rat := ((126876402354171715967874840430363628481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082P06AtanArgument : Rat := ((3743565343074979147 : Rat) / 288264742000000000)
theorem q11EdgeS001G021082P06U_exact : q11EdgeS001G021082X - pinnedEdge 6 = q11EdgeS001G021082P06U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (32 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (11230696029224937441 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 6) = N3.frac (11230696029224937441) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P06U = N3.frac (11230696029224937441) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11230696029224937441 : Int) * 8017826439554045000 = (11230696029224937441 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 6) = q11EdgeS001G021082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P06LogArgument_exact : q11EdgeS001G021082P06U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P06LogArgument := by
  have hBridge1 : q11EdgeS001G021082P06U = N3.frac (11230696029224937441) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11230696029224937441 : Int) * (11230696029224937441 : Int) * (64285540814811894020098475862025000000 : Int) = (126128533300848776891874840430363628481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082P06U * q11EdgeS001G021082P06U) = N3.frac (126128533300848776891874840430363628481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06U ^ 2) = (q11EdgeS001G021082P06U * q11EdgeS001G021082P06U) := pow_two q11EdgeS001G021082P06U
  have hBridge8 : (q11EdgeS001G021082P06U ^ 2) = N3.frac (126128533300848776891874840430363628481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((126128533300848776891874840430363628481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (126876402354171715967874840430363628481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P06U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (126876402354171715967874840430363628481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P06LogArgument = N3.frac (126876402354171715967874840430363628481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126876402354171715967874840430363628481 : Int) * 64285540814811894020098475862025000000 = (126876402354171715967874840430363628481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P06U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P06AtanArgument_exact : q11EdgeS001G021082P06U / q11EdgeS001G021082Y = q11EdgeS001G021082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P06U = N3.frac (11230696029224937441) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11230696029224937441 : Int) * 1603565287910809 * (288264742000000000 : Int) = (3743565343074979147 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P06U / q11EdgeS001G021082Y) = N3.frac (3743565343074979147) (288264742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P06AtanArgument = N3.frac (3743565343074979147) (288264742000000000) := rfl
  have hInt10 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3743565343074979147 : Int) * 288264742000000000 = (3743565343074979147 : Int) * 288264742000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P06U / q11EdgeS001G021082Y) = q11EdgeS001G021082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P06LogK : Int := 1
def q11EdgeS001G021082P06LogDown : Rat := ((542509551567 : Rat) / 549755813888)
def q11EdgeS001G021082P06LogUp : Rat := ((1085019103135 : Rat) / 1099511627776)
def q11EdgeS001G021082P06LogY : Rat := ((-7246262321 : Rat) / 1092265365455)
theorem q11EdgeS001G021082P06LogK_exact : logRed q11EdgeS001G021082P06LogArgument = q11EdgeS001G021082P06LogK := by
  have hBridge1 : q11EdgeS001G021082P06LogArgument = N3.frac (126876402354171715967874840430363628481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2101760852136376287902237801855350079 : Int) * 126876402354171715967874840430363628481 + (4148115612748492821938721052957424998 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P06LogArgument.num = (126876402354171715967874840430363628481 : Int) ∧ q11EdgeS001G021082P06LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (-2101760852136376287902237801855350079) (4148115612748492821938721052957424998) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 126876402354171715967874840430363628481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (126876402354171715967874840430363628481 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 126876402354171715967874840430363628481 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128571081629623788040196951724050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126876402354171715967874840430363628481 : Int) * 1 * (128571081629623788040196951724050000000 : Int) = (126876402354171715967874840430363628481 : Int) * 64285540814811894020098475862025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P06LogArgument / pow2z (1 : Int)) = N3.frac (126876402354171715967874840430363628481) (128571081629623788040196951724050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (128571081629623788040196951724050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128571081629623788040196951724049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (126876402354171715967874840430363628481 : Int) * 3 ≤ (4 : Int) * 128571081629623788040196951724050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133655119455980004257163285605109114557 rfl
  have hBridge42 : (q11EdgeS001G021082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (128571081629623788040196951724050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128571081629623788040196951724049999999 rfl
  have hInt45 : (2 : Int) * 128571081629623788040196951724050000000 ≤ (126876402354171715967874840430363628481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123487043803267571823230617842990885443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 126876402354171715967874840430363628481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G021082P06LogDown_exact : rdn (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK) = q11EdgeS001G021082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogArgument = N3.frac (126876402354171715967874840430363628481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128571081629623788040196951724050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126876402354171715967874840430363628481 : Int) * 1 * (128571081629623788040196951724050000000 : Int) = (126876402354171715967874840430363628481 : Int) * 64285540814811894020098475862025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK) = N3.frac (126876402354171715967874840430363628481) (128571081629623788040196951724050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128571081629623788040196951724050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085019103134 : Int) * 128571081629623788040196951724050000000 ≤ (126876402354171715967874840430363628481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55356222850985024675943468557324288256 rfl
  have hInt18 : (126876402354171715967874840430363628481 : Int) * 1099511627776 < ((1085019103134 : Int)+1) * 128571081629623788040196951724050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73214858778638763364253483166725711743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK)) = N3.frac (1085019103134) 1099511627776 := root129_rdn_cert (1085019103134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P06LogDown = N3.frac (542509551567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085019103134 : Int) * 549755813888 = (542509551567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK)) = q11EdgeS001G021082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P06LogUp_exact : rup (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK) = q11EdgeS001G021082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogArgument = N3.frac (126876402354171715967874840430363628481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128571081629623788040196951724050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126876402354171715967874840430363628481 : Int) * 1 * (128571081629623788040196951724050000000 : Int) = (126876402354171715967874840430363628481 : Int) * 64285540814811894020098475862025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK) = N3.frac (126876402354171715967874840430363628481) (128571081629623788040196951724050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128571081629623788040196951724050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085019103135 : Int)-1) * 128571081629623788040196951724050000000 < (126876402354171715967874840430363628481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55356222850985024675943468557324288255 rfl
  have hInt18 : (126876402354171715967874840430363628481 : Int) * 1099511627776 ≤ (1085019103135 : Int) * 128571081629623788040196951724050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73214858778638763364253483166725711744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK)) = N3.frac (1085019103135) 1099511627776 := root129_rup_cert (1085019103135 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P06LogUp = N3.frac (1085019103135) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085019103135 : Int) * 1099511627776 = (1085019103135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P06LogArgument / pow2z q11EdgeS001G021082P06LogK)) = q11EdgeS001G021082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P06LogY_exact : logCoordinate q11EdgeS001G021082P06LogDown = q11EdgeS001G021082P06LogY := by
  have hBridge1 : q11EdgeS001G021082P06LogDown = N3.frac (542509551567) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542509551567 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7246262321 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P06LogDown - (1 : Rat)) = N3.frac (-7246262321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542509551567 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092265365455 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P06LogDown + (1 : Rat)) = N3.frac (1092265365455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7246262321 : Int) * 549755813888 * (1092265365455 : Int) = (-7246262321 : Int) * 549755813888 * (1092265365455 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P06LogDown - (1 : Rat)) / (q11EdgeS001G021082P06LogDown + (1 : Rat))) = N3.frac (-7246262321) (1092265365455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P06LogDown = ((q11EdgeS001G021082P06LogDown - (1 : Rat)) / (q11EdgeS001G021082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P06LogDown = N3.frac (-7246262321) (1092265365455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt23 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7246262321 : Int) * 1092265365455 = (-7246262321 : Int) * 1092265365455 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P06LogDown = q11EdgeS001G021082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P06LogH0 : Rat := ((1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588 : Rat) / 1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125)
def q11EdgeS001G021082P06LogH1 : Rat := ((468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743 : Rat) / 1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125)
def q11EdgeS001G021082P06LogH2 : Rat := ((235367156566686507629818891474826164207036299877034023924247765997180052448 : Rat) / 1176798786318038285022661445423207878015348054773957335887064161382787703125)
def q11EdgeS001G021082P06LogH3 : Rat := ((140916780684737406214477334211135252781997685382703 : Rat) / 986383698076538001731559385891687388232446077483125)
def q11EdgeS001G021082P06LogH4 : Rat := ((13123952489156614479690644 : Rat) / 118111319228681926028345475)
def q11EdgeS001G021082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P06LogP1 : Rat := ((52508317624744307041 : Rat) / 1193043628572544707357025)
def q11EdgeS001G021082P06LogP2 : Rat := ((2757123419781033626413769174139282175681 : Rat) / 1423353099677544014042654236495941397160816850625)
def q11EdgeS001G021082P06LogP3 : Rat := ((144771912256483744561007769849123127271680339339989167269921 : Rat) / 1698122346779276024563725029470718438694585937624758060443094027969390625)
def q11EdgeS001G021082P06LogP4 : Rat := ((7601729551905061766433813473748451261819977649564504516200300039450432947813761 : Rat) / 2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625)
def q11EdgeS001G021082P06LogP5 : Rat := ((399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201 : Rat) / 2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625)
def q11EdgeS001G021082P06LogP6 : Rat := ((20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241 : Rat) / 2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625)
theorem q11EdgeS001G021082P06LogH6_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 6 0 = q11EdgeS001G021082P06LogH6 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P06LogH5_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 5 1 = q11EdgeS001G021082P06LogH5 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52508317624744307041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193043628572544707357025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH6)) = q11EdgeS001G021082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 5 0 q11EdgeS001G021082P06LogH6 q11EdgeS001G021082P06LogH5 q11EdgeS001G021082P06LogH6_exact hBridge32
theorem q11EdgeS001G021082P06LogH4_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 4 2 = q11EdgeS001G021082P06LogH4 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH4 = N3.frac (13123952489156614479690644) (118111319228681926028345475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13123479914297991780927275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52508317624744307041 : Int) * (1 : Int) * (13123479914297991780927275 : Int) = (52508317624744307041 : Int) * 1193043628572544707357025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH5) = N3.frac (52508317624744307041) (13123479914297991780927275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13123479914297991780927275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118111319228681926028345475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13123479914297991780927275 + (52508317624744307041 : Int) * 9) * (118111319228681926028345475 : Int) = (13123952489156614479690644 : Int) * 9 * 13123479914297991780927275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH5)) = N3.frac (13123952489156614479690644) (118111319228681926028345475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118111319228681926028345475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118111319228681926028345475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13123952489156614479690644 : Int) * 118111319228681926028345475 = (13123952489156614479690644 : Int) * 118111319228681926028345475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH5)) = q11EdgeS001G021082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 4 1 q11EdgeS001G021082P06LogH5 q11EdgeS001G021082P06LogH4 q11EdgeS001G021082P06LogH5_exact hBridge32
theorem q11EdgeS001G021082P06LogH3_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 3 3 = q11EdgeS001G021082P06LogH3 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH3 = N3.frac (140916780684737406214477334211135252781997685382703) (986383698076538001731559385891687388232446077483125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P06LogH4 = N3.frac (13123952489156614479690644) (118111319228681926028345475) := rfl
  have hInt19 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118111319228681926028345475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140911956868076857390222769413098198318920868211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52508317624744307041 : Int) * (13123952489156614479690644 : Int) * (140911956868076857390222769413098198318920868211875 : Int) = (689116665792689179223542576722066153831024404 : Int) * 1193043628572544707357025 * 118111319228681926028345475 := rfl
  have hBridge23 : ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH4) = N3.frac (689116665792689179223542576722066153831024404) (140911956868076857390222769413098198318920868211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140911956868076857390222769413098198318920868211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (986383698076538001731559385891687388232446077483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140911956868076857390222769413098198318920868211875 + (689116665792689179223542576722066153831024404 : Int) * 7) * (986383698076538001731559385891687388232446077483125 : Int) = (140916780684737406214477334211135252781997685382703 : Int) * 7 * 140911956868076857390222769413098198318920868211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH4)) = N3.frac (140916780684737406214477334211135252781997685382703) (986383698076538001731559385891687388232446077483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (986383698076538001731559385891687388232446077483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (986383698076538001731559385891687388232446077483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140916780684737406214477334211135252781997685382703 : Int) * 986383698076538001731559385891687388232446077483125 = (140916780684737406214477334211135252781997685382703 : Int) * 986383698076538001731559385891687388232446077483125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH4)) = q11EdgeS001G021082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 3 2 q11EdgeS001G021082P06LogH4 q11EdgeS001G021082P06LogH3 q11EdgeS001G021082P06LogH4_exact hBridge32
theorem q11EdgeS001G021082P06LogH2_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 2 4 = q11EdgeS001G021082P06LogH2 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH2 = N3.frac (235367156566686507629818891474826164207036299877034023924247765997180052448) (1176798786318038285022661445423207878015348054773957335887064161382787703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P06LogH3 = N3.frac (140916780684737406214477334211135252781997685382703) (986383698076538001731559385891687388232446077483125) := rfl
  have hInt19 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (986383698076538001731559385891687388232446077483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52508317624744307041 : Int) * (140916780684737406214477334211135252781997685382703 : Int) * (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) = (7399303078850625286602390184588603966688922242556746834933720622511823 : Int) * 1193043628572544707357025 * 986383698076538001731559385891687388232446077483125 := rfl
  have hBridge23 : ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH3) = N3.frac (7399303078850625286602390184588603966688922242556746834933720622511823) (1176798786318038285022661445423207878015348054773957335887064161382787703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1176798786318038285022661445423207878015348054773957335887064161382787703125 + (7399303078850625286602390184588603966688922242556746834933720622511823 : Int) * 5) * (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) = (235367156566686507629818891474826164207036299877034023924247765997180052448 : Int) * 5 * 1176798786318038285022661445423207878015348054773957335887064161382787703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH3)) = N3.frac (235367156566686507629818891474826164207036299877034023924247765997180052448) (1176798786318038285022661445423207878015348054773957335887064161382787703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235367156566686507629818891474826164207036299877034023924247765997180052448 : Int) * 1176798786318038285022661445423207878015348054773957335887064161382787703125 = (235367156566686507629818891474826164207036299877034023924247765997180052448 : Int) * 1176798786318038285022661445423207878015348054773957335887064161382787703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH3)) = q11EdgeS001G021082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 2 3 q11EdgeS001G021082P06LogH3 q11EdgeS001G021082P06LogH2 q11EdgeS001G021082P06LogH3_exact hBridge32
theorem q11EdgeS001G021082P06LogH1_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 1 5 = q11EdgeS001G021082P06LogH1 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH1 = N3.frac (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743) (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P06LogH2 = N3.frac (235367156566686507629818891474826164207036299877034023924247765997180052448) (1176798786318038285022661445423207878015348054773957335887064161382787703125) := rfl
  have hInt19 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1176798786318038285022661445423207878015348054773957335887064161382787703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52508317624744307041 : Int) * (235367156566686507629818891474826164207036299877034023924247765997180052448 : Int) * (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) = (12358733415436497911714563920824332452848170117911333971010280470455737345116784242733795686368 : Int) * 1193043628572544707357025 * 1176798786318038285022661445423207878015348054773957335887064161382787703125 := rfl
  have hBridge23 : ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH2) = N3.frac (12358733415436497911714563920824332452848170117911333971010280470455737345116784242733795686368) (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 + (12358733415436497911714563920824332452848170117911333971010280470455737345116784242733795686368 : Int) * 3) * (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) = (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743 : Int) * 3 * 1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH2)) = N3.frac (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743) (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743 : Int) * 1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 = (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743 : Int) * 1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH2)) = q11EdgeS001G021082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 1 4 q11EdgeS001G021082P06LogH2 q11EdgeS001G021082P06LogH1 q11EdgeS001G021082P06LogH2_exact hBridge32
theorem q11EdgeS001G021082P06LogH0_exact : hsum (q11EdgeS001G021082P06LogY ^ 2) 0 6 = q11EdgeS001G021082P06LogH0 := by
  have hBridge1 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt2 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge6 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge8 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P06LogH0 = N3.frac (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588) (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P06LogH1 = N3.frac (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743) (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125) := rfl
  have hInt19 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52508317624744307041 : Int) * (468003123442961794543544214051156733174404525177076166699278549855980586172086756799774696823420743 : Int) * (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) = (24574056655115456375178038315658336869740937685757087773757649350155510828979709635173802963191407149693387024720351463 : Int) * 1193043628572544707357025 * 1403972294128639074136897498461707726525855031020874766095922618726530391304224920046595889083203125 := rfl
  have hBridge23 : ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH1) = N3.frac (24574056655115456375178038315658336869740937685757087773757649350155510828979709635173802963191407149693387024720351463) (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 + (24574056655115456375178038315658336869740937685757087773757649350155510828979709635173802963191407149693387024720351463 : Int) * 1) * (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) = (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588 : Int) * 1 * 1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH1)) = N3.frac (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588) (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588 : Int) * 1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 = (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588 : Int) * 1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P06LogY ^ 2) * q11EdgeS001G021082P06LogH1)) = q11EdgeS001G021082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 0 5 q11EdgeS001G021082P06LogH1 q11EdgeS001G021082P06LogH0 q11EdgeS001G021082P06LogH1_exact hBridge32
theorem q11EdgeS001G021082P06LogP0_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P06LogP0 := by
  have hBridge1 : q11EdgeS001G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P06LogP1_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P06LogP1 := by
  have hBridge1 : q11EdgeS001G021082P06LogP1 = N3.frac (52508317624744307041) (1193043628572544707357025) := rfl
  have hBridge2 : q11EdgeS001G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt4 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge8 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge10 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52508317624744307041 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1 * 1193043628572544707357025 := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogP0 * (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52508317624744307041 : Int) * 1193043628572544707357025 = (52508317624744307041 : Int) * 1193043628572544707357025 := rfl
  have hBridge19 : (q11EdgeS001G021082P06LogP0 * (q11EdgeS001G021082P06LogY ^ 2)) = q11EdgeS001G021082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 0 q11EdgeS001G021082P06LogP0 q11EdgeS001G021082P06LogP1 q11EdgeS001G021082P06LogP0_exact hBridge19
theorem q11EdgeS001G021082P06LogP2_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P06LogP2 := by
  have hBridge1 : q11EdgeS001G021082P06LogP2 = N3.frac (2757123419781033626413769174139282175681) (1423353099677544014042654236495941397160816850625) := rfl
  have hBridge2 : q11EdgeS001G021082P06LogP1 = N3.frac (52508317624744307041) (1193043628572544707357025) := rfl
  have hBridge3 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt4 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge8 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge10 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge9.trans hBridge8
  have hInt11 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1423353099677544014042654236495941397160816850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52508317624744307041 : Int) * (52508317624744307041 : Int) * (1423353099677544014042654236495941397160816850625 : Int) = (2757123419781033626413769174139282175681 : Int) * 1193043628572544707357025 * 1193043628572544707357025 := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogP1 * (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (2757123419781033626413769174139282175681) (1423353099677544014042654236495941397160816850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423353099677544014042654236495941397160816850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1423353099677544014042654236495941397160816850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2757123419781033626413769174139282175681 : Int) * 1423353099677544014042654236495941397160816850625 = (2757123419781033626413769174139282175681 : Int) * 1423353099677544014042654236495941397160816850625 := rfl
  have hBridge19 : (q11EdgeS001G021082P06LogP1 * (q11EdgeS001G021082P06LogY ^ 2)) = q11EdgeS001G021082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 1 q11EdgeS001G021082P06LogP1 q11EdgeS001G021082P06LogP2 q11EdgeS001G021082P06LogP1_exact hBridge19
theorem q11EdgeS001G021082P06LogP3_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P06LogP3 := by
  have hBridge1 : q11EdgeS001G021082P06LogP3 = N3.frac (144771912256483744561007769849123127271680339339989167269921) (1698122346779276024563725029470718438694585937624758060443094027969390625) := rfl
  have hBridge2 : q11EdgeS001G021082P06LogP2 = N3.frac (2757123419781033626413769174139282175681) (1423353099677544014042654236495941397160816850625) := rfl
  have hBridge3 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt4 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge8 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge10 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge9.trans hBridge8
  have hInt11 : (1423353099677544014042654236495941397160816850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1698122346779276024563725029470718438694585937624758060443094027969390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2757123419781033626413769174139282175681 : Int) * (52508317624744307041 : Int) * (1698122346779276024563725029470718438694585937624758060443094027969390625 : Int) = (144771912256483744561007769849123127271680339339989167269921 : Int) * 1423353099677544014042654236495941397160816850625 * 1193043628572544707357025 := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogP2 * (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (144771912256483744561007769849123127271680339339989167269921) (1698122346779276024563725029470718438694585937624758060443094027969390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1698122346779276024563725029470718438694585937624758060443094027969390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1698122346779276024563725029470718438694585937624758060443094027969390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144771912256483744561007769849123127271680339339989167269921 : Int) * 1698122346779276024563725029470718438694585937624758060443094027969390625 = (144771912256483744561007769849123127271680339339989167269921 : Int) * 1698122346779276024563725029470718438694585937624758060443094027969390625 := rfl
  have hBridge19 : (q11EdgeS001G021082P06LogP2 * (q11EdgeS001G021082P06LogY ^ 2)) = q11EdgeS001G021082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 2 q11EdgeS001G021082P06LogP2 q11EdgeS001G021082P06LogP3 q11EdgeS001G021082P06LogP2_exact hBridge19
theorem q11EdgeS001G021082P06LogP4_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P06LogP4 := by
  have hBridge1 : q11EdgeS001G021082P06LogP4 = N3.frac (7601729551905061766433813473748451261819977649564504516200300039450432947813761) (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625) := rfl
  have hBridge2 : q11EdgeS001G021082P06LogP3 = N3.frac (144771912256483744561007769849123127271680339339989167269921) (1698122346779276024563725029470718438694585937624758060443094027969390625) := rfl
  have hBridge3 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt4 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge8 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge10 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge9.trans hBridge8
  have hInt11 : (1698122346779276024563725029470718438694585937624758060443094027969390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144771912256483744561007769849123127271680339339989167269921 : Int) * (52508317624744307041 : Int) * (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 : Int) = (7601729551905061766433813473748451261819977649564504516200300039450432947813761 : Int) * 1698122346779276024563725029470718438694585937624758060443094027969390625 * 1193043628572544707357025 := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogP3 * (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (7601729551905061766433813473748451261819977649564504516200300039450432947813761) (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7601729551905061766433813473748451261819977649564504516200300039450432947813761 : Int) * 2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 = (7601729551905061766433813473748451261819977649564504516200300039450432947813761 : Int) * 2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 := rfl
  have hBridge19 : (q11EdgeS001G021082P06LogP3 * (q11EdgeS001G021082P06LogY ^ 2)) = q11EdgeS001G021082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 3 q11EdgeS001G021082P06LogP3 q11EdgeS001G021082P06LogP4 q11EdgeS001G021082P06LogP3_exact hBridge19
theorem q11EdgeS001G021082P06LogP5_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P06LogP5 := by
  have hBridge1 : q11EdgeS001G021082P06LogP5 = N3.frac (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201) (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625) := rfl
  have hBridge2 : q11EdgeS001G021082P06LogP4 = N3.frac (7601729551905061766433813473748451261819977649564504516200300039450432947813761) (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625) := rfl
  have hBridge3 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt4 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge8 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge10 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge9.trans hBridge8
  have hInt11 : (2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7601729551905061766433813473748451261819977649564504516200300039450432947813761 : Int) * (52508317624744307041 : Int) * (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 : Int) = (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201 : Int) * 2025934046361672545652088742368986618363427173190295477771894110716494071146067705694943562890625 * 1193043628572544707357025 := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogP4 * (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201) (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201 : Int) * 2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 = (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201 : Int) * 2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 := rfl
  have hBridge19 : (q11EdgeS001G021082P06LogP4 * (q11EdgeS001G021082P06LogY ^ 2)) = q11EdgeS001G021082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 4 q11EdgeS001G021082P06LogP4 q11EdgeS001G021082P06LogP5 q11EdgeS001G021082P06LogP4_exact hBridge19
theorem q11EdgeS001G021082P06LogP6_exact : (q11EdgeS001G021082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P06LogP6 := by
  have hBridge1 : q11EdgeS001G021082P06LogP6 = N3.frac (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241) (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625) := rfl
  have hBridge2 : q11EdgeS001G021082P06LogP5 = N3.frac (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201) (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625) := rfl
  have hBridge3 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hInt4 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge8 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge10 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge9.trans hBridge8
  have hInt11 : (2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399154029808836198354505892089451049562718611668931912251861299370647245513795113999580031868991201 : Int) * (52508317624744307041 : Int) * (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 : Int) = (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241 : Int) * 2417027705919987829711540905556448523404841489758831129004252472353639135487305886446050514036475933409986189212900390625 * 1193043628572544707357025 := rfl
  have hBridge15 : (q11EdgeS001G021082P06LogP5 * (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241) (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241 : Int) * 2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 = (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241 : Int) * 2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 := rfl
  have hBridge19 : (q11EdgeS001G021082P06LogP5 * (q11EdgeS001G021082P06LogY ^ 2)) = q11EdgeS001G021082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06LogY ^ 2) 5 q11EdgeS001G021082P06LogP5 q11EdgeS001G021082P06LogP6 q11EdgeS001G021082P06LogP5_exact hBridge19
def q11EdgeS001G021082P06LogPositive : QI := ⟨((186883625099 : Rat) / 274877906944), ((373767250199 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082P06LogPositive_exact : logPos q11EdgeS001G021082P06LogArgument q11EdgeS001G021082P06LogK = q11EdgeS001G021082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P06LogArgument q11EdgeS001G021082P06LogK q11EdgeS001G021082P06LogDown q11EdgeS001G021082P06LogUp q11EdgeS001G021082P06LogY q11EdgeS001G021082P06LogH0 q11EdgeS001G021082P06LogP6 q11EdgeS001G021082P06LogPositive
    q11EdgeS001G021082P06LogDown_exact q11EdgeS001G021082P06LogUp_exact q11EdgeS001G021082P06LogY_exact q11EdgeS001G021082P06LogH0_exact q11EdgeS001G021082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06LogDown = N3.frac (542509551567) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082P06LogUp = N3.frac (1085019103135) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P06LogY = N3.frac (-7246262321) (1092265365455) := rfl
  have hBridge7 : q11EdgeS001G021082P06LogH0 = N3.frac (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588) (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125) := rfl
  have hBridge8 : q11EdgeS001G021082P06LogP6 = N3.frac (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241) (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542509551567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542509551566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092265365455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092265365454 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7246262321 : Int) * 1 < (0 : Int) * 1092265365455 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7246262320 rfl
  have hBridge16 : q11EdgeS001G021082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082P06LogY) = N3.frac (7246262321) (1092265365455) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7246262321) (1092265365455))
  have hInt18 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7246262321 : Int) * (1675024774259206681446473025588934485056424893340555729487720720990422076403531959016748180030241013260270122511564691054588 : Int) * (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) = (-12137668908456020063117027263667964793601909263580112803787539292683849294129496825942378544898460094936756755037605107542866778578748 : Int) * 1092265365455 * 1675000200202551565990097847550618826719555152402869972399946963341071920892702979307113006227277821853120429124539970703125 := rfl
  have hBridge22 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0) = N3.frac (-12137668908456020063117027263667964793601909263580112803787539292683849294129496825942378544898460094936756755037605107542866778578748) (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12137668908456020063117027263667964793601909263580112803787539292683849294129496825942378544898460094936756755037605107542866778578748 : Int) * (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) = (-24275337816912040126234054527335929587203818527160225607575078585367698588258993651884757089796920189873513510075210215085733557157496 : Int) * 1 * 1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) = N3.frac (-24275337816912040126234054527335929587203818527160225607575078585367698588258993651884757089796920189873513510075210215085733557157496) (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3149677712059115431529448057709490954788586941502178386003596567685013392385570374548324942597364694166280475684176159080226545881907587808111384241943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7246262321 : Int) * (20958906578399028259817302199863296079797559788462961015117360975785951400376044533112410681966317427332320964471346241 : Int) * (3149677712059115431529448057709490954788586941502178386003596567685013392385570374548324942597364694166280475684176159080226545881907587808111384241943359375 : Int) = (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * 1092265365455 * 2883619504631155778634683869547314442351249387306499382390596399344120950575042120864722994859326818904751019989098020136514121474311933837890625 := rfl
  have hBridge32 : ((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) = N3.frac (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361) (3149677712059115431529448057709490954788586941502178386003596567685013392385570374548324942597364694166280475684176159080226545881907587808111384241943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092265365455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7246262321 : Int) * (-7246262321 : Int) * (1193043628572544707357025 : Int) = (52508317624744307041 : Int) * 1092265365455 * 1092265365455 := rfl
  have hBridge37 : (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) = N3.frac (52508317624744307041) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082P06LogY ^ 2) = (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogY) := pow_two q11EdgeS001G021082P06LogY
  have hBridge39 : (q11EdgeS001G021082P06LogY ^ 2) = N3.frac (52508317624744307041) (1193043628572544707357025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193043628572544707357025 - (52508317624744307041 : Int) * 1) * (1193043628572544707357025 : Int) = (1192991120254919963049984 : Int) * 1 * 1193043628572544707357025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2)) = N3.frac (1192991120254919963049984) (1193043628572544707357025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3149677712059115431529448057709490954788586941502178386003596567685013392385570374548324942597364694166280475684176159080226545881907587808111384241943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193043628572544707357025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3149539088228637197220495087929601043008260385810489466390910884835488138397563442158235050978481969132197003937721874296313775863744601472683212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1192991120254919963049984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * 1193043628572544707357025 * (3149539088228637197220495087929601043008260385810489466390910884835488138397563442158235050978481969132197003937721874296313775863744601472683212800000000000 : Int) = (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * 3149677712059115431529448057709490954788586941502178386003596567685013392385570374548324942597364694166280475684176159080226545881907587808111384241943359375 * (1192991120254919963049984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))) = N3.frac (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361) (3149539088228637197220495087929601043008260385810489466390910884835488138397563442158235050978481969132197003937721874296313775863744601472683212800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3149539088228637197220495087929601043008260385810489466390910884835488138397563442158235050978481969132197003937721874296313775863744601472683212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * (1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 : Int) = (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * 1 * 3149539088228637197220495087929601043008260385810489466390910884835488138397563442158235050978481969132197003937721874296313775863744601472683212800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2)))) = N3.frac (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361) (1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G021082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G021082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G021082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085019103135 : Int) * 549755813888 - (542509551567 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G021082P06LogUp - q11EdgeS001G021082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085019103134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542509551567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085019103134 : Int) = (1 : Int) * 1099511627776 * (542509551567 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082P06LogUp - q11EdgeS001G021082P06LogDown) / q11EdgeS001G021082P06LogDown) = N3.frac (1) (1085019103134) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8083816993120168806199270725685976010387868323580256297070004604411086221887079501539469964178103720772638976773486144027205358050277810446553579520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24275337816912040126234054527335929587203818527160225607575078585367698588258993651884757089796920189873513510075210215085733557157496 : Int) * 1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 - (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * 1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875) * (8083816993120168806199270725685976010387868323580256297070004604411086221887079501539469964178103720772638976773486144027205358050277810446553579520000000000 : Int) = (-107260231321350066337014825303256258988801742202438647165600926640937522995924588750964838959784591908896502225959353236715743167879710763696916884199858483 : Int) * 1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 * 1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) = N3.frac (-107260231321350066337014825303256258988801742202438647165600926640937522995924588750964838959784591908896502225959353236715743167879710763696916884199858483) (8083816993120168806199270725685976010387868323580256297070004604411086221887079501539469964178103720772638976773486144027205358050277810446553579520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8083816993120168806199270725685976010387868323580256297070004604411086221887079501539469964178103720772638976773486144027205358050277810446553579520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (394717626617195742490198765902635547382220132987317202005371318574760069428080053786106931844633970740851512537767878126328386623548721213210624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-107260231321350066337014825303256258988801742202438647165600926640937522995924588750964838959784591908896502225959353236715743167879710763696916884199858483 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8083816993120168806199270725685976010387868323580256297070004604411086221887079501539469964178103720772638976773486144027205358050277810446553579520000000000) * (394717626617195742490198765902635547382220132987317202005371318574760069428080053786106931844633970740851512537767878126328386623548721213210624000000000000000000000 : Int) = (268360094024534655775734945249660826777987493125625861496870835790461369685963828308425325904734651212014249009131951583099583461163885861482876850209893268681411833 : Int) * 8083816993120168806199270725685976010387868323580256297070004604411086221887079501539469964178103720772638976773486144027205358050277810446553579520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogK : Rat) * L2.lo)) = N3.frac (268360094024534655775734945249660826777987493125625861496870835790461369685963828308425325904734651212014249009131951583099583461163885861482876850209893268681411833) (394717626617195742490198765902635547382220132987317202005371318574760069428080053786106931844633970740851512537767878126328386623548721213210624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24275337816912040126234054527335929587203818527160225607575078585367698588258993651884757089796920189873513510075210215085733557157496 : Int) * 1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 + (151873735028411910982128315274739813733904066802883884907936844231793532993682116731310498382210440164803852950327095950303285361 : Int) * 1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875) * (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 : Int) = (-1608903469820250995055222356160288690456591841788819155174082584592836557294750555442198572700564797606401556767573547690328362138402307105080976916291931651 : Int) * 1829544705811438151249656774366085549378238227334348991794273833336353409485307069535651090427821300876214970849842076808803821435546875 * 1574769544114318598610247543964800521504130192905244733195455442417744069198781721079117525489240984566098501968860937148156887931872300736341606400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) = N3.frac (-1608903469820250995055222356160288690456591841788819155174082584592836557294750555442198572700564797606401556767573547690328362138402307105080976916291931651) (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085019103134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1608903469820250995055222356160288690456591841788819155174082584592836557294750555442198572700564797606401556767573547690328362138402307105080976916291931651 : Int) * 1085019103134 + (1 : Int) * 121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000) * (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 : Int) = (-1608903469708495124078794722349174345537449604404033714171443762517003974549887373765576491901656789223052491725148382263616681474814289925411677716291931651 : Int) * 121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 * 1085019103134 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogUp - q11EdgeS001G021082P06LogDown) / q11EdgeS001G021082P06LogDown)) = N3.frac (-1608903469708495124078794722349174345537449604404033714171443762517003974549887373765576491901656789223052491725148382263616681474814289925411677716291931651) (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1184152879851587227470596297707906642146660398961951606016113955724280208284240161358320795533901912222554537613303634378985159870646163639631872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1608903469708495124078794722349174345537449604404033714171443762517003974549887373765576491901656789223052491725148382263616681474814289925411677716291931651 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000) * (1184152879851587227470596297707906642146660398961951606016113955724280208284240161358320795533901912222554537613303634378985159870646163639631872000000000000000000000 : Int) = (805080282074695333255893164968674590406106674587012698098702235515434526195049995926887915075760772795549456901682119125262705956684857425175682854511126219625273621 : Int) * 121257254896802532092989060885289640155818024853703844456050069066166293328306192523092049462671555811589584651602292160408080370754167156698303692800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogUp - q11EdgeS001G021082P06LogDown) / q11EdgeS001G021082P06LogDown)) + ((q11EdgeS001G021082P06LogK : Rat) * L2.hi)) = N3.frac (805080282074695333255893164968674590406106674587012698098702235515434526195049995926887915075760772795549456901682119125262705956684857425175682854511126219625273621) (1184152879851587227470596297707906642146660398961951606016113955724280208284240161358320795533901912222554537613303634378985159870646163639631872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (394717626617195742490198765902635547382220132987317202005371318574760069428080053786106931844633970740851512537767878126328386623548721213210624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747534500396 : Int) * 394717626617195742490198765902635547382220132987317202005371318574760069428080053786106931844633970740851512537767878126328386623548721213210624000000000000000000000 ≤ (268360094024534655775734945249660826777987493125625861496870835790461369685963828308425325904734651212014249009131951583099583461163885861482876850209893268681411833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256219347953166258418390470529085165959657427724918651140756961970494342363065118547218248221280803195626317723536074424649582382419179766220371107124445655657873408 rfl
  have hInt115 : (268360094024534655775734945249660826777987493125625861496870835790461369685963828308425325904734651212014249009131951583099583461163885861482876850209893268681411833 : Int) * 1099511627776 < ((747534500396 : Int)+1) * 394717626617195742490198765902635547382220132987317202005371318574760069428080053786106931844633970740851512537767878126328386623548721213210624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138498278664029484071808295373550381422562705262398550864614356604265727065014935238888683623353167545225194814231803701678804241129541446990252892875554344342126591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogK : Rat) * L2.lo))) = N3.frac (747534500396) 1099511627776 := root129_rdn_cert (747534500396 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1184152879851587227470596297707906642146660398961951606016113955724280208284240161358320795533901912222554537613303634378985159870646163639631872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747534500398 : Int)-1) * 1184152879851587227470596297707906642146660398961951606016113955724280208284240161358320795533901912222554537613303634378985159870646163639631872000000000000000000000 < (805080282074695333255893164968674590406106674587012698098702235515434526195049995926887915075760772795549456901682119125262705956684857425175682854511126219625273621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784474692759282344702030972846777725817473020338229860936350486476163105519700602561622828712027256434987285771714230280365854288476593618009390443177875775103696895 rfl
  have hInt119 : (805080282074695333255893164968674590406106674587012698098702235515434526195049995926887915075760772795549456901682119125262705956684857425175682854511126219625273621 : Int) * 1099511627776 ≤ (747534500398 : Int) * 1184152879851587227470596297707906642146660398961951606016113955724280208284240161358320795533901912222554537613303634378985159870646163639631872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399678187092304882768565324861128916329187378623721745079763469248117102764539558796697966821874655787567251841589404098619305582169570021622481556822124224896303104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogUp - q11EdgeS001G021082P06LogDown) / q11EdgeS001G021082P06LogDown)) + ((q11EdgeS001G021082P06LogK : Rat) * L2.hi))) = N3.frac (747534500398) 1099511627776 := root129_rup_cert (747534500398 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082P06LogPositive.lo = N3.frac (186883625099) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G021082P06LogPositive.hi = N3.frac (373767250199) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747534500396 : Int) * 274877906944 = (186883625099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogK : Rat) * L2.lo))) = q11EdgeS001G021082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747534500398 : Int) * 549755813888 = (373767250199 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082P06LogY * q11EdgeS001G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P06LogY) * q11EdgeS001G021082P06LogP6) / ((1 : Rat) - (q11EdgeS001G021082P06LogY ^ 2))))) + ((q11EdgeS001G021082P06LogUp - q11EdgeS001G021082P06LogDown) / q11EdgeS001G021082P06LogDown)) + ((q11EdgeS001G021082P06LogK : Rat) * L2.hi))) = q11EdgeS001G021082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082P06LogValue : QI := ⟨((186883625099 : Rat) / 274877906944), ((373767250199 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082P06LogValue_exact : logI q11EdgeS001G021082P06LogArgument = q11EdgeS001G021082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P06LogArgument q11EdgeS001G021082P06LogK q11EdgeS001G021082P06LogPositive q11EdgeS001G021082P06LogValue q11EdgeS001G021082P06LogK_exact q11EdgeS001G021082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06LogArgument = N3.frac (126876402354171715967874840430363628481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (126876402354171715967874840430363628481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126876402354171715967874840430363628480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P06LogPositive.lo = N3.frac (186883625099) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G021082P06LogPositive.hi = N3.frac (373767250199) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G021082P06LogValue.lo = N3.frac (186883625099) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G021082P06LogValue.hi = N3.frac (373767250199) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186883625099 : Int) * 274877906944 = (186883625099 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G021082P06LogPositive.lo = q11EdgeS001G021082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373767250199 : Int) * 549755813888 = (373767250199 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G021082P06LogPositive.hi = q11EdgeS001G021082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P06AtanMagnitude : Rat := ((3743565343074979147 : Rat) / 288264742000000000)
def q11EdgeS001G021082P06AtanReduced : Rat := ((288264742000000000 : Rat) / 3743565343074979147)
def q11EdgeS001G021082P06AtanRatio : Rat := ((288264742000000000 : Rat) / 3743565343074979147)
def q11EdgeS001G021082P06AtanDown : Rat := ((84665394259 : Rat) / 1099511627776)
def q11EdgeS001G021082P06AtanUp : Rat := ((21166348565 : Rat) / 274877906944)
def q11EdgeS001G021082P06AtanIndex : Nat := 0
theorem q11EdgeS001G021082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P06AtanArgument = q11EdgeS001G021082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P06AtanArgument = N3.frac (3743565343074979147) (288264742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt5 : (0 : Int) * 288264742000000000 ≤ (3743565343074979147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3743565343074979147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P06AtanMagnitude = N3.frac (3743565343074979147) (288264742000000000) := rfl
  have hInt8 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3743565343074979147 : Int) * 288264742000000000 = (3743565343074979147 : Int) * 288264742000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P06AtanArgument = q11EdgeS001G021082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P06AtanMagnitude = q11EdgeS001G021082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P06AtanMagnitude = N3.frac (3743565343074979147) (288264742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt5 : (1 : Int) * 288264742000000000 < (3743565343074979147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3455300601074979146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 288264742000000000 * (3743565343074979147 : Int) = (288264742000000000 : Int) * 1 * (3743565343074979147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P06AtanMagnitude) = N3.frac (288264742000000000) (3743565343074979147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P06AtanReduced = N3.frac (288264742000000000) (3743565343074979147) := rfl
  have hInt14 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (288264742000000000 : Int) * 3743565343074979147 = (288264742000000000 : Int) * 3743565343074979147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P06AtanMagnitude) = q11EdgeS001G021082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P06AtanIndex_exact : atIdx q11EdgeS001G021082P06AtanReduced = q11EdgeS001G021082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P06AtanReduced = N3.frac (288264742000000000) (3743565343074979147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3743565343074979147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743565343074979146 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (288264742000000000 : Int) * 8 < (1 : Int) * 3743565343074979147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437447407074979146 rfl
  have hBridge13 : q11EdgeS001G021082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P06AtanIndex]
theorem q11EdgeS001G021082P06AtanRatio_exact : (q11EdgeS001G021082P06AtanReduced - (q11EdgeS001G021082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P06AtanReduced * ((q11EdgeS001G021082P06AtanIndex : Rat) / 4)) = q11EdgeS001G021082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P06AtanReduced = N3.frac (288264742000000000) (3743565343074979147) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((288264742000000000 : Int) * 1 - (0 : Int) * 3743565343074979147) * (3743565343074979147 : Int) = (288264742000000000 : Int) * 3743565343074979147 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P06AtanReduced - ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (288264742000000000) (3743565343074979147) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288264742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3743565343074979147 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P06AtanReduced * ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P06AtanReduced * ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (288264742000000000 : Int) * 1 * (3743565343074979147 : Int) = (288264742000000000 : Int) * 3743565343074979147 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P06AtanReduced - ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P06AtanReduced * ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (288264742000000000) (3743565343074979147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P06AtanRatio = N3.frac (288264742000000000) (3743565343074979147) := rfl
  have hInt35 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3743565343074979147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (288264742000000000 : Int) * 3743565343074979147 = (288264742000000000 : Int) * 3743565343074979147 := rfl
  have hBridge38 : ((q11EdgeS001G021082P06AtanReduced - ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P06AtanReduced * ((q11EdgeS001G021082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P06AtanDown_exact : rdn q11EdgeS001G021082P06AtanRatio = q11EdgeS001G021082P06AtanDown := by
  have hBridge1 : q11EdgeS001G021082P06AtanRatio = N3.frac (288264742000000000) (3743565343074979147) := rfl
  have hInt2 : 0 < (3743565343074979147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84665394259 : Int) * 3743565343074979147 ≤ (288264742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1076968913041482927 rfl
  have hInt4 : (288264742000000000 : Int) * 1099511627776 < ((84665394259 : Int)+1) * 3743565343074979147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2666596430033496219 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P06AtanRatio) = N3.frac (84665394259) 1099511627776 := root129_rdn_cert (84665394259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84665394259 : Int) * 1099511627776 = (84665394259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P06AtanRatio) = q11EdgeS001G021082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P06AtanUp_exact : rup q11EdgeS001G021082P06AtanRatio = q11EdgeS001G021082P06AtanUp := by
  have hBridge1 : q11EdgeS001G021082P06AtanRatio = N3.frac (288264742000000000) (3743565343074979147) := rfl
  have hInt2 : 0 < (3743565343074979147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84665394260 : Int)-1) * 3743565343074979147 < (288264742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076968913041482926 rfl
  have hInt4 : (288264742000000000 : Int) * 1099511627776 ≤ (84665394260 : Int) * 3743565343074979147 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2666596430033496220 rfl
  have hBridge5 : (rup q11EdgeS001G021082P06AtanRatio) = N3.frac (84665394260) 1099511627776 := root129_rup_cert (84665394260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P06AtanUp = N3.frac (21166348565) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84665394260 : Int) * 274877906944 = (21166348565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P06AtanRatio) = q11EdgeS001G021082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P06AtanH0 : Rat := ((8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G021082P06AtanH1 : Rat := ((2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G021082P06AtanH2 : Rat := ((1219263008317164454523006790158486866178632836021211714481685020961545406493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082P06AtanH3 : Rat := ((144024628259916187212080217540855888316190432734255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G021082P06AtanH4 : Rat := ((13233669954895633730336207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P06AtanP1 : Rat := ((7168228985031910159081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082P06AtanP2 : Rat := ((51383506781851608879481788583822574726764561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082P06AtanP3 : Rat := ((368328742666252430614333255909279138284274369493610652249943128441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082P06AtanP4 : Rat := ((2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082P06AtanP5 : Rat := ((18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082P06AtanP6 : Rat := ((135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082P06AtanH6_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 6 0 = q11EdgeS001G021082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P06AtanH5_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 5 1 = q11EdgeS001G021082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7168228985031910159081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH6)) = q11EdgeS001G021082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P06AtanDown ^ 2) 5 0 q11EdgeS001G021082P06AtanH6 q11EdgeS001G021082P06AtanH5 q11EdgeS001G021082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f66c9be0730b7ed : q11EdgeS001G021082P06AtanH4 = N3.frac (13233669954895633730336207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanH4_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 4 2 = q11EdgeS001G021082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH4 = N3.frac (13233669954895633730336207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f66c9be0730b7ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7168228985031910159081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7168228985031910159081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH5) = N3.frac (-7168228985031910159081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7168228985031910159081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13233669954895633730336207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH5)) = N3.frac (13233669954895633730336207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13233669954895633730336207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13233669954895633730336207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH5)) = q11EdgeS001G021082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P06AtanDown ^ 2) 4 1 q11EdgeS001G021082P06AtanH5 q11EdgeS001G021082P06AtanH4 q11EdgeS001G021082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19f3160ac373448d : q11EdgeS001G021082P06AtanH3 = N3.frac (144024628259916187212080217540855888316190432734255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanH3_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 3 3 = q11EdgeS001G021082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH3 = N3.frac (144024628259916187212080217540855888316190432734255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19f3160ac373448d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P06AtanH4 = N3.frac (13233669954895633730336207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f66c9be0730b7ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7168228985031910159081 : Int) * (13233669954895633730336207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-94861976549028812869225842579447232820984145767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH4) = N3.frac (-94861976549028812869225842579447232820984145767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-94861976549028812869225842579447232820984145767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144024628259916187212080217540855888316190432734255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH4)) = N3.frac (144024628259916187212080217540855888316190432734255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144024628259916187212080217540855888316190432734255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144024628259916187212080217540855888316190432734255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH4)) = q11EdgeS001G021082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P06AtanDown ^ 2) 3 2 q11EdgeS001G021082P06AtanH4 q11EdgeS001G021082P06AtanH3 q11EdgeS001G021082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a290d0ecaacccf7f : q11EdgeS001G021082P06AtanH2 = N3.frac (1219263008317164454523006790158486866178632836021211714481685020961545406493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanH2_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 2 4 = q11EdgeS001G021082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH2 = N3.frac (1219263008317164454523006790158486866178632836021211714481685020961545406493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a290d0ecaacccf7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P06AtanH3 = N3.frac (144024628259916187212080217540855888316190432734255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19f3160ac373448d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7168228985031910159081 : Int) * (144024628259916187212080217540855888316190432734255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1032401514851177175643675571271133057962700902718444699317615306848019655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH3) = N3.frac (-1032401514851177175643675571271133057962700902718444699317615306848019655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1032401514851177175643675571271133057962700902718444699317615306848019655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219263008317164454523006790158486866178632836021211714481685020961545406493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH3)) = N3.frac (1219263008317164454523006790158486866178632836021211714481685020961545406493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219263008317164454523006790158486866178632836021211714481685020961545406493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219263008317164454523006790158486866178632836021211714481685020961545406493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH3)) = q11EdgeS001G021082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P06AtanDown ^ 2) 2 3 q11EdgeS001G021082P06AtanH3 q11EdgeS001G021082P06AtanH2 q11EdgeS001G021082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_458daca8826af55c : q11EdgeS001G021082P06AtanH1 = N3.frac (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanH1_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 1 5 = q11EdgeS001G021082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH1 = N3.frac (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_458daca8826af55c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P06AtanH2 = N3.frac (1219263008317164454523006790158486866178632836021211714481685020961545406493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a290d0ecaacccf7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7168228985031910159081 : Int) * (1219263008317164454523006790158486866178632836021211714481685020961545406493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8739956436596301192480510966412546034531892583942011218929685871796373673696547533109796440312933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH2) = N3.frac (-8739956436596301192480510966412546034531892583942011218929685871796373673696547533109796440312933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8739956436596301192480510966412546034531892583942011218929685871796373673696547533109796440312933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH2)) = N3.frac (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH2)) = q11EdgeS001G021082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P06AtanDown ^ 2) 1 4 q11EdgeS001G021082P06AtanH2 q11EdgeS001G021082P06AtanH1 q11EdgeS001G021082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8cca692679ac70b2 : q11EdgeS001G021082P06AtanH0 = N3.frac (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanH0_exact : hsum (-q11EdgeS001G021082P06AtanDown ^ 2) 0 6 = q11EdgeS001G021082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge8 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (-7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P06AtanH0 = N3.frac (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cca692679ac70b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P06AtanH1 = N3.frac (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_458daca8826af55c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7168228985031910159081 : Int) * (2458325070052054843973769559659420146331591830737991938069903371162867409602943287743411413971432347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17621837021777740535440599076283481842067025399334945145063815649693185437899790703514057247767568727461437347182199193107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH1) = N3.frac (-17621837021777740535440599076283481842067025399334945145063815649693185437899790703514057247767568727461437347182199193107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17621837021777740535440599076283481842067025399334945145063815649693185437899790703514057247767568727461437347182199193107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH1)) = N3.frac (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P06AtanDown ^ 2)) * q11EdgeS001G021082P06AtanH1)) = q11EdgeS001G021082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P06AtanDown ^ 2) 0 5 q11EdgeS001G021082P06AtanH1 q11EdgeS001G021082P06AtanH0 q11EdgeS001G021082P06AtanH1_exact hBridge33
theorem q11EdgeS001G021082P06AtanP0_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_727c89c1310e2c25 : q11EdgeS001G021082P06AtanP1 = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanP1_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP1 = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_727c89c1310e2c25
  have hBridge2 : q11EdgeS001G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge10 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7168228985031910159081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06AtanP0 * (q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7168228985031910159081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7168228985031910159081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P06AtanP0 * (q11EdgeS001G021082P06AtanDown ^ 2)) = q11EdgeS001G021082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06AtanDown ^ 2) 0 q11EdgeS001G021082P06AtanP0 q11EdgeS001G021082P06AtanP1 q11EdgeS001G021082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_994cf34abe34a2d1 : q11EdgeS001G021082P06AtanP2 = N3.frac (51383506781851608879481788583822574726764561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanP2_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP2 = N3.frac (51383506781851608879481788583822574726764561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_994cf34abe34a2d1
  have hBridge2 : q11EdgeS001G021082P06AtanP1 = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_727c89c1310e2c25
  have hBridge3 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge10 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7168228985031910159081 : Int) * (7168228985031910159081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51383506781851608879481788583822574726764561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06AtanP1 * (q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (51383506781851608879481788583822574726764561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51383506781851608879481788583822574726764561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51383506781851608879481788583822574726764561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P06AtanP1 * (q11EdgeS001G021082P06AtanDown ^ 2)) = q11EdgeS001G021082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06AtanDown ^ 2) 1 q11EdgeS001G021082P06AtanP1 q11EdgeS001G021082P06AtanP2 q11EdgeS001G021082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d9f74abec81a784 : q11EdgeS001G021082P06AtanP3 = N3.frac (368328742666252430614333255909279138284274369493610652249943128441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanP3_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP3 = N3.frac (368328742666252430614333255909279138284274369493610652249943128441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d9f74abec81a784
  have hBridge2 : q11EdgeS001G021082P06AtanP2 = N3.frac (51383506781851608879481788583822574726764561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_994cf34abe34a2d1
  have hBridge3 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge10 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51383506781851608879481788583822574726764561 : Int) * (7168228985031910159081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (368328742666252430614333255909279138284274369493610652249943128441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06AtanP2 * (q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (368328742666252430614333255909279138284274369493610652249943128441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368328742666252430614333255909279138284274369493610652249943128441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (368328742666252430614333255909279138284274369493610652249943128441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P06AtanP2 * (q11EdgeS001G021082P06AtanDown ^ 2)) = q11EdgeS001G021082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06AtanDown ^ 2) 2 q11EdgeS001G021082P06AtanP2 q11EdgeS001G021082P06AtanP3 q11EdgeS001G021082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e974a3d7fd8579f2 : q11EdgeS001G021082P06AtanP4 = N3.frac (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanP4_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP4 = N3.frac (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e974a3d7fd8579f2
  have hBridge2 : q11EdgeS001G021082P06AtanP3 = N3.frac (368328742666252430614333255909279138284274369493610652249943128441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d9f74abec81a784
  have hBridge3 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge10 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368328742666252430614333255909279138284274369493610652249943128441 : Int) * (7168228985031910159081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06AtanP3 * (q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P06AtanP3 * (q11EdgeS001G021082P06AtanDown ^ 2)) = q11EdgeS001G021082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06AtanDown ^ 2) 3 q11EdgeS001G021082P06AtanP3 q11EdgeS001G021082P06AtanP4 q11EdgeS001G021082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c7701f8ea6e5b56 : q11EdgeS001G021082P06AtanP5 = N3.frac (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanP5_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP5 = N3.frac (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c7701f8ea6e5b56
  have hBridge2 : q11EdgeS001G021082P06AtanP4 = N3.frac (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e974a3d7fd8579f2
  have hBridge3 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge10 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2640264769200590283228949828609323538259972485703385442293989887218725918186755125522721 : Int) * (7168228985031910159081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06AtanP4 * (q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P06AtanP4 * (q11EdgeS001G021082P06AtanDown ^ 2)) = q11EdgeS001G021082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06AtanDown ^ 2) 4 q11EdgeS001G021082P06AtanP4 q11EdgeS001G021082P06AtanP5 q11EdgeS001G021082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45b668edafe51061 : q11EdgeS001G021082P06AtanP6 = N3.frac (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanP6_exact : (q11EdgeS001G021082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P06AtanP6 = N3.frac (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_45b668edafe51061
  have hBridge2 : q11EdgeS001G021082P06AtanP5 = N3.frac (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c7701f8ea6e5b56
  have hBridge3 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84665394259 : Int) * (84665394259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7168228985031910159081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P06AtanDown ^ 2) = (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanDown) := pow_two q11EdgeS001G021082P06AtanDown
  have hBridge10 : (q11EdgeS001G021082P06AtanDown ^ 2) = N3.frac (7168228985031910159081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18926022446742257816152268137685073863573382436427179152032301228502012924388391526560759095390807150389979401 : Int) * (7168228985031910159081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P06AtanP5 * (q11EdgeS001G021082P06AtanDown ^ 2)) = N3.frac (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P06AtanP5 * (q11EdgeS001G021082P06AtanDown ^ 2)) = q11EdgeS001G021082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P06AtanDown ^ 2) 5 q11EdgeS001G021082P06AtanP5 q11EdgeS001G021082P06AtanP6 q11EdgeS001G021082P06AtanP5_exact hBridge19
def q11EdgeS001G021082P06AtanSeries : QI := ⟨((11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Rat) / (45045 * 2 ^ 520)), ((11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082P06AtanShifted : QI := ⟨((11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Rat) / (45045 * 2 ^ 520)), ((11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082P06AtanPositive : QI := ⟨((4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G021082P06AtanValue : QI := ⟨((821305088995 : Rat) / 549755813888), ((205326272249 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c4ae3cee2ddd39d2 : q11EdgeS001G021082P06AtanSeries.lo = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_411376b1a4b695b2 : q11EdgeS001G021082P06AtanSeries.hi = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanSeries_exact : atser q11EdgeS001G021082P06AtanRatio = q11EdgeS001G021082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P06AtanRatio q11EdgeS001G021082P06AtanDown q11EdgeS001G021082P06AtanUp q11EdgeS001G021082P06AtanH0 q11EdgeS001G021082P06AtanP6 q11EdgeS001G021082P06AtanSeries
    q11EdgeS001G021082P06AtanDown_exact q11EdgeS001G021082P06AtanUp_exact q11EdgeS001G021082P06AtanH0_exact q11EdgeS001G021082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06AtanDown = N3.frac (84665394259) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P06AtanUp = N3.frac (21166348565) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G021082P06AtanH0 = N3.frac (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cca692679ac70b2
  have hBridge7 : q11EdgeS001G021082P06AtanP6 = N3.frac (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_45b668edafe51061
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84665394259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84665394259 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (84665394259 : Int) * (8929873990549360522622319331914152662710363546753924526813170854763650824850454948688207091867910017197943053538387865354733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (756051302093051248648148954789509216330287577211142599718167127252492525348174322946204668296836434356399319071657953611519876336677847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanH0) = N3.frac (756051302093051248648148954789509216330287577211142599718167127252492525348174322946204668296836434356399319071657953611519876336677847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84665394259 : Int) * (135666062674102403689131611935164651798325153973353087364049305978412674592097492501967182309425029977516742705835074518874223090481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) = N3.frac (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) / (13 : Rat)) = N3.frac (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((756051302093051248648148954789509216330287577211142599718167127252492525348174322946204668296836434356399319071657953611519876336677847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanH0) - ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) / (13 : Rat))) = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((756051302093051248648148954789509216330287577211142599718167127252492525348174322946204668296836434356399319071657953611519876336677847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11486220683869083837279903997830905190585652517030819521892105553377634837342606208444347823306800294649348926962989043971130834787895294948579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11882129220696184376439603117654072974944916760644876848551976714406792953423175073454875927750600280422893659069678418865873558099134948826074994626493509506171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanH0) + ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) / (13 : Rat))) = N3.frac (11882129220696184376439603117654072974944916760644876848551976714406792953423175073454875927750600280422893659069678418865873558099134948826074994626493509506171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21166348565 : Int) * 1099511627776 - (84665394259 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082P06AtanUp - q11EdgeS001G021082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11882129220696184376439603117654072974944916760644876848551976714406792953423175073454875927750600280422893659069678418865873558099134948826074994626493509506171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanH0) + ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P06AtanUp - q11EdgeS001G021082P06AtanDown)) = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P06AtanSeries.lo = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4ae3cee2ddd39d2
  have hBridge52 : q11EdgeS001G021082P06AtanSeries.hi = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_411376b1a4b695b2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanH0) - ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) / (13 : Rat))) = q11EdgeS001G021082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanH0) + ((q11EdgeS001G021082P06AtanDown * q11EdgeS001G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P06AtanUp - q11EdgeS001G021082P06AtanDown)) = q11EdgeS001G021082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2ee0e4df527102d1 : q11EdgeS001G021082P06AtanShifted.lo = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7f1eac677a4d746 : q11EdgeS001G021082P06AtanShifted.hi = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanShifted_exact : atanS q11EdgeS001G021082P06AtanReduced = q11EdgeS001G021082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P06AtanReduced q11EdgeS001G021082P06AtanRatio q11EdgeS001G021082P06AtanIndex q11EdgeS001G021082P06AtanSeries q11EdgeS001G021082P06AtanShifted
    q11EdgeS001G021082P06AtanIndex_exact q11EdgeS001G021082P06AtanRatio_exact q11EdgeS001G021082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06AtanSeries.lo = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4ae3cee2ddd39d2
  have hBridge5 : q11EdgeS001G021082P06AtanSeries.hi = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_411376b1a4b695b2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P06AtanSeries.lo) = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P06AtanSeries.hi) = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P06AtanShifted.lo = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ee0e4df527102d1
  have hBridge17 : q11EdgeS001G021082P06AtanShifted.hi = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f1eac677a4d746
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P06AtanSeries.lo) = q11EdgeS001G021082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P06AtanSeries.hi) = q11EdgeS001G021082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b8dd197d21cdab3d : q11EdgeS001G021082P06AtanPositive.lo = N3.frac (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79beaadfacaf901a : q11EdgeS001G021082P06AtanPositive.hi = N3.frac (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P06AtanPositive_exact : atanP q11EdgeS001G021082P06AtanMagnitude = q11EdgeS001G021082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P06AtanMagnitude q11EdgeS001G021082P06AtanReduced q11EdgeS001G021082P06AtanShifted q11EdgeS001G021082P06AtanPositive
    q11EdgeS001G021082P06AtanReduced_exact q11EdgeS001G021082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06AtanMagnitude = N3.frac (3743565343074979147) (288264742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt7 : (1 : Int) * 288264742000000000 < (3743565343074979147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3455300601074979146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P06AtanShifted.lo = N3.frac (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ee0e4df527102d1
  have hBridge24 : q11EdgeS001G021082P06AtanShifted.hi = N3.frac (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f1eac677a4d746
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11882129220836803539888586987716657022160949936887322451888320339897243678669499943430012270108919468835388654910572822978237319427460402890548535438115350484091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P06AtanShifted.hi) = N3.frac (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11882129220696104776930263904903080625210211792471906089980033690827506241131690166445453143489575761092478142943636498877809704585060228889389914512099515853701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P06AtanShifted.lo) = N3.frac (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P06AtanPositive.lo = N3.frac (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8dd197d21cdab3d
  have hBridge46 : q11EdgeS001G021082P06AtanPositive.hi = N3.frac (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79beaadfacaf901a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P06AtanShifted.hi) = q11EdgeS001G021082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P06AtanShifted.lo) = q11EdgeS001G021082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P06AtanValue_exact : atanI q11EdgeS001G021082P06AtanArgument = q11EdgeS001G021082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P06AtanArgument q11EdgeS001G021082P06AtanMagnitude q11EdgeS001G021082P06AtanPositive q11EdgeS001G021082P06AtanValue
    q11EdgeS001G021082P06AtanMagnitude_exact q11EdgeS001G021082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06AtanArgument = N3.frac (3743565343074979147) (288264742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt7 : (0 : Int) * 288264742000000000 ≤ (3743565343074979147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3743565343074979147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P06AtanPositive.lo = N3.frac (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8dd197d21cdab3d
  have hBridge10 : q11EdgeS001G021082P06AtanPositive.hi = N3.frac (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79beaadfacaf901a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1642610177990 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 940355834967318483360104153828453975026308618972671039622602739353398787932321408643774130551382453987034479842345078051374746760907709464585987415813535680112748749737951232 rfl
  have hInt13 : (4405640966449454054804702158577141256362369909021902385172826234242123000564466042660278389588254000203886942673963074498458247735435104634198072674262353634221981657610843057 : Int) * 1099511627776 < ((1642610177990 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2008641763686315727334778444043530101205664200307526029222894454164408149248649897850563895625024601190199333888173789920829079661280441137157683089455302719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P06AtanPositive.lo) = N3.frac (1642610177990) 1099511627776 := root129_rdn_cert (1642610177990 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1642610177992 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 942025173881701720367657721232870475462332568402186132988872390950403126442589422937308747661273075178626218535880936857818915073490908342781171537772275385878453218101428223 rfl
  have hInt17 : (4405640966452137670751116822069630778981219423947896681353323230774699092673254414571939368064963599697153282157241813954116366855250422019430311840515136936180704587773905999 : Int) * 1099511627776 ≤ (1642610177992 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2006972424771932490327224876639113600769640250878010935856624802567403810738381883557029278515133979998607595194637931114384911348697242258962498967496563014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G021082P06AtanPositive.hi) = N3.frac (1642610177992) 1099511627776 := root129_rup_cert (1642610177992 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P06AtanValue.lo = N3.frac (821305088995) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G021082P06AtanValue.hi = N3.frac (205326272249) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642610177990 : Int) * 549755813888 = (821305088995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P06AtanPositive.lo) = q11EdgeS001G021082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642610177992 : Int) * 137438953472 = (205326272249 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P06AtanPositive.hi) = q11EdgeS001G021082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P06 : EV := ⟨⟨((-839391417705 : Rat) / 1099511627776), ((-419695708851 : Rat) / 549755813888)⟩, ⟨((186883625099 : Rat) / 549755813888), ((373767250199 : Rat) / 1099511627776)⟩, ⟨((821305088995 : Rat) / 549755813888), ((205326272249 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G021082P06AtU_exact : edge q11EdgeS001G021082P06U q11EdgeS001G021082Y = q11EdgeS001G021082P06 := by
  refine q11Edge082_exact q11EdgeS001G021082P06U q11EdgeS001G021082Y q11EdgeS001G021082P06LogArgument q11EdgeS001G021082P06AtanArgument q11EdgeS001G021082P06LogValue q11EdgeS001G021082P06AtanValue q11EdgeS001G021082P06
    q11EdgeS001G021082P06LogArgument_exact q11EdgeS001G021082P06AtanArgument_exact q11EdgeS001G021082P06LogValue_exact q11EdgeS001G021082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P06U = N3.frac (11230696029224937441) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (11230696029224937441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11230696029224937441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P06LogValue.lo = N3.frac (186883625099) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G021082P06LogValue.hi = N3.frac (373767250199) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186883625099 : Int) * (549755813888 : Int) = (186883625099 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) = N3.frac (186883625099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373767250199 : Int) * (1099511627776 : Int) = (373767250199 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) = N3.frac (373767250199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P06AtanValue.lo = N3.frac (821305088995) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G021082P06AtanValue.hi = N3.frac (205326272249) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186883625099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362872188789 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) - (1 : Rat)) = N3.frac (-362872188789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11230696029224937441 : Int) * (-362872188789 : Int) * (4407846699889759244737576960000 : Int) = (-4075307249748784160437266548949 : Int) * 8017826439554045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4075307249748784160437266548949) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (821305088995 : Int) * (6887260468577748819902464 : Int) = (1109781091792643973234375 : Int) * 1603565287910809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.lo) = N3.frac (1109781091792643973234375) (6887260468577748819902464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4075307249748784160437266548949 : Int) * 6887260468577748819902464 + (1109781091792643973234375 : Int) * 4407846699889759244737576960000) * (4407846699889759244737576960000 : Int) = (-3365047351001492017567266548949 : Int) * 4407846699889759244737576960000 * 6887260468577748819902464 := rfl
  have hBridge57 : ((q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.lo)) = N3.frac (-3365047351001492017567266548949) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373767250199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725744377577 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) - (1 : Rat)) = N3.frac (-725744377577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11230696029224937441 : Int) * (-725744377577 : Int) * (8815693399779518489475153920000 : Int) = (-8150614499486337624845308160457 : Int) * 8017826439554045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) - (1 : Rat))) = N3.frac (-8150614499486337624845308160457) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1721815117144437204975616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (205326272249 : Int) * (1721815117144437204975616 : Int) = (277445272948498803553125 : Int) * 1603565287910809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.hi) = N3.frac (277445272948498803553125) (1721815117144437204975616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1721815117144437204975616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8150614499486337624845308160457 : Int) * 1721815117144437204975616 + (277445272948498803553125 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-6730094701990023750653308160457 : Int) * 8815693399779518489475153920000 * 1721815117144437204975616 := rfl
  have hBridge77 : ((q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.hi)) = N3.frac (-6730094701990023750653308160457) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4407846699889759244737576960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-839391417705 : Int) * 4407846699889759244737576960000 ≤ (-3365047351001492017567266548949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3803367611349154331155104792576 rfl
  have hInt80 : (-3365047351001492017567266548949 : Int) * 1099511627776 < ((-839391417705 : Int)+1) * 4407846699889759244737576960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604479088540604913582472167423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.lo))) = N3.frac (-839391417705) 1099511627776 := root129_rdn_cert (-839391417705 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-839391417702 : Int)-1) * 8815693399779518489475153920000 < (-6730094701990023750653308160457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4225331909530934359517579706367 rfl
  have hInt84 : (-6730094701990023750653308160457 : Int) * 1099511627776 ≤ (-839391417702 : Int) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4590361490248584129957574213632 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.hi))) = N3.frac (-839391417702) 1099511627776 := root129_rup_cert (-839391417702 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P06.g.lo = N3.frac (-839391417705) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-839391417705 : Int) * 1099511627776 = (-839391417705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.lo))) = q11EdgeS001G021082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P06.g.hi = N3.frac (-419695708851) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-839391417702 : Int) * 549755813888 = (-419695708851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P06AtanValue.hi))) = q11EdgeS001G021082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P06.l.lo = N3.frac (186883625099) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186883625099 : Int) * 549755813888 = (186883625099 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.lo) = q11EdgeS001G021082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P06.l.hi = N3.frac (373767250199) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373767250199 : Int) * 1099511627776 = (373767250199 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P06LogValue.hi) = q11EdgeS001G021082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P06.a.lo = N3.frac (821305088995) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (821305088995 : Int) * 549755813888 = (821305088995 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G021082P06AtanValue.lo = q11EdgeS001G021082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P06.a.hi = N3.frac (205326272249) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205326272249 : Int) * 137438953472 = (205326272249 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G021082P06AtanValue.hi = q11EdgeS001G021082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P06_exact : edge (q11EdgeS001G021082X - pinnedEdge 6) q11EdgeS001G021082Y = q11EdgeS001G021082P06 := by
  rw [q11EdgeS001G021082P06U_exact]
  exact q11EdgeS001G021082P06AtU_exact

end Li2Lean.P0.Q11Data
end
