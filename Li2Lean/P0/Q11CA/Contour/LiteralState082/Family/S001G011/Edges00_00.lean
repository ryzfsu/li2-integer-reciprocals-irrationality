/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082P00U : Rat := ((10778874688641748803279 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082P00LogArgument : Rat := ((116388905236772655517750950530414028641151841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082P00AtanArgument : Rat := ((10778874688641748803279 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082P00U_exact : q11EdgeS001G011082X - pinnedEdge 0 = q11EdgeS001G011082P00U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (8 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (10778874688641748803279 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 0) = N3.frac (10778874688641748803279) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P00U = N3.frac (10778874688641748803279) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10778874688641748803279 : Int) * 5007809373708773605000 = (10778874688641748803279 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 0) = q11EdgeS001G011082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P00LogArgument_exact : q11EdgeS001G011082P00U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P00LogArgument := by
  have hBridge1 : q11EdgeS001G011082P00U = N3.frac (10778874688641748803279) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10778874688641748803279 : Int) * (10778874688641748803279 : Int) * (25078154723405459334410359353144696025000000 : Int) = (116184139553441757207848450530414028641151841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082P00U * q11EdgeS001G011082P00U) = N3.frac (116184139553441757207848450530414028641151841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00U ^ 2) = (q11EdgeS001G011082P00U * q11EdgeS001G011082P00U) := pow_two q11EdgeS001G011082P00U
  have hBridge8 : (q11EdgeS001G011082P00U ^ 2) = N3.frac (116184139553441757207848450530414028641151841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116184139553441757207848450530414028641151841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (116388905236772655517750950530414028641151841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P00U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (116388905236772655517750950530414028641151841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P00LogArgument = N3.frac (116388905236772655517750950530414028641151841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116388905236772655517750950530414028641151841 : Int) * 25078154723405459334410359353144696025000000 = (116388905236772655517750950530414028641151841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P00U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P00AtanArgument_exact : q11EdgeS001G011082P00U / q11EdgeS001G011082Y = q11EdgeS001G011082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P00U = N3.frac (10778874688641748803279) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10778874688641748803279 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (10778874688641748803279 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P00U / q11EdgeS001G011082Y) = N3.frac (10778874688641748803279) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P00AtanArgument = N3.frac (10778874688641748803279) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10778874688641748803279 : Int) * 452510423450000000000 = (10778874688641748803279 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P00U / q11EdgeS001G011082Y) = q11EdgeS001G011082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P00LogK : Int := 2
def q11EdgeS001G011082P00LogDown : Rat := ((1275721400391 : Rat) / 1099511627776)
def q11EdgeS001G011082P00LogUp : Rat := ((159465175049 : Rat) / 137438953472)
def q11EdgeS001G011082P00LogY : Rat := ((176209772615 : Rat) / 2375233028167)
theorem q11EdgeS001G011082P00LogK_exact : logRed q11EdgeS001G011082P00LogArgument = q11EdgeS001G011082P00LogK := by
  have hBridge1 : q11EdgeS001G011082P00LogArgument = N3.frac (116388905236772655517750950530414028641151841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6503630638351898174797248029322845265689761 : Int) * 116388905236772655517750950530414028641151841 + (-30183658184214325218711733168042386680810256 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P00LogArgument.num = (116388905236772655517750950530414028641151841 : Int) ∧ q11EdgeS001G011082P00LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (6503630638351898174797248029322845265689761) (-30183658184214325218711733168042386680810256) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116388905236772655517750950530414028641151841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116388905236772655517750950530414028641151841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116388905236772655517750950530414028641151841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116388905236772655517750950530414028641151841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (116388905236772655517750950530414028641151841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P00LogArgument / pow2z (2 : Int)) = N3.frac (116388905236772655517750950530414028641151841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100312618893621837337641437412578784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100312618893621837337641437412578784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116388905236772655517750950530414028641151841 : Int) * 3 ≤ (4 : Int) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52083759864169382797312898059073050476544477 rfl
  have hBridge42 : (q11EdgeS001G011082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100312618893621837337641437412578784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100312618893621837337641437412578784099999999 rfl
  have hInt45 : (2 : Int) * 100312618893621837337641437412578784100000000 ≤ (116388905236772655517750950530414028641151841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148541477923074291877969976766084517723455523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116388905236772655517750950530414028641151841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G011082P00LogDown_exact : rdn (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK) = q11EdgeS001G011082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogArgument = N3.frac (116388905236772655517750950530414028641151841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116388905236772655517750950530414028641151841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (116388905236772655517750950530414028641151841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK) = N3.frac (116388905236772655517750950530414028641151841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100312618893621837337641437412578784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275721400391 : Int) * 100312618893621837337641437412578784100000000 ≤ (116388905236772655517750950530414028641151841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90577774814110047261593135790701494389135616 rfl
  have hInt18 : (116388905236772655517750950530414028641151841 : Int) * 1099511627776 < ((1275721400391 : Int)+1) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9734844079511790076048301621877289710864383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK)) = N3.frac (1275721400391) 1099511627776 := root129_rdn_cert (1275721400391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P00LogDown = N3.frac (1275721400391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275721400391 : Int) * 1099511627776 = (1275721400391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK)) = q11EdgeS001G011082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P00LogUp_exact : rup (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK) = q11EdgeS001G011082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogArgument = N3.frac (116388905236772655517750950530414028641151841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116388905236772655517750950530414028641151841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (116388905236772655517750950530414028641151841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK) = N3.frac (116388905236772655517750950530414028641151841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100312618893621837337641437412578784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275721400392 : Int)-1) * 100312618893621837337641437412578784100000000 < (116388905236772655517750950530414028641151841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90577774814110047261593135790701494389135615 rfl
  have hInt18 : (116388905236772655517750950530414028641151841 : Int) * 1099511627776 ≤ (1275721400392 : Int) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9734844079511790076048301621877289710864384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK)) = N3.frac (1275721400392) 1099511627776 := root129_rup_cert (1275721400392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P00LogUp = N3.frac (159465175049) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275721400392 : Int) * 137438953472 = (159465175049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P00LogArgument / pow2z q11EdgeS001G011082P00LogK)) = q11EdgeS001G011082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P00LogY_exact : logCoordinate q11EdgeS001G011082P00LogDown = q11EdgeS001G011082P00LogY := by
  have hBridge1 : q11EdgeS001G011082P00LogDown = N3.frac (1275721400391) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1275721400391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176209772615 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P00LogDown - (1 : Rat)) = N3.frac (176209772615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1275721400391 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2375233028167 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P00LogDown + (1 : Rat)) = N3.frac (2375233028167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176209772615 : Int) * 1099511627776 * (2375233028167 : Int) = (176209772615 : Int) * 1099511627776 * (2375233028167 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P00LogDown - (1 : Rat)) / (q11EdgeS001G011082P00LogDown + (1 : Rat))) = N3.frac (176209772615) (2375233028167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P00LogDown = ((q11EdgeS001G011082P00LogDown - (1 : Rat)) / (q11EdgeS001G011082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P00LogDown = N3.frac (176209772615) (2375233028167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt23 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176209772615 : Int) * 2375233028167 = (176209772615 : Int) * 2375233028167 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P00LogDown = q11EdgeS001G011082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P00LogH0 : Rat := ((3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132 : Rat) / 3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157)
def q11EdgeS001G011082P00LogH1 : Rat := ((234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311 : Rat) / 702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413)
def q11EdgeS001G011082P00LogH2 : Rat := ((124934337366063003114649703960451543884887205119914536949144909380707034250592 : Rat) / 622215148860823082867504769959191333627311997341922537890868396602595368258585)
def q11EdgeS001G011082P00LogH3 : Rat := ((3164634009271807491163069418364458706495882275560079 : Rat) / 22057593508098512205716411631275703484302499457058453)
def q11EdgeS001G011082P00LogH4 : Rat := ((62338500274734412804622804 : Rat) / 558531461871442284922609011)
def q11EdgeS001G011082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P00LogP1 : Rat := ((31049883965030003938225 : Rat) / 5641731938095376615379889)
def q11EdgeS001G011082P00LogP2 : Rat := ((964095294241827358825759456360559009616150625 : Rat) / 31829139261325414438263220247151087278935785652321)
def q11EdgeS001G011082P00LogP3 : Rat := ((29935047017440198796753694759282161446384147892063218289314795140625 : Rat) / 179571471532705074420636297246519865404707647140525984961289580549089572369)
def q11EdgeS001G011082P00LogP4 : Rat := ((929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625 : Rat) / 1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041)
def q11EdgeS001G011082P00LogP5 : Rat := ((28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625 : Rat) / 5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449)
def q11EdgeS001G011082P00LogP6 : Rat := ((896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625 : Rat) / 32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161)
theorem q11EdgeS001G011082P00LogH6_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 6 0 = q11EdgeS001G011082P00LogH6 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P00LogH5_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 5 1 = q11EdgeS001G011082P00LogH5 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31049883965030003938225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5641731938095376615379889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH6)) = q11EdgeS001G011082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 5 0 q11EdgeS001G011082P00LogH6 q11EdgeS001G011082P00LogH5 q11EdgeS001G011082P00LogH6_exact hBridge32
theorem q11EdgeS001G011082P00LogH4_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 4 2 = q11EdgeS001G011082P00LogH4 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH4 = N3.frac (62338500274734412804622804) (558531461871442284922609011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62059051319049142769178779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31049883965030003938225 : Int) * (1 : Int) * (62059051319049142769178779 : Int) = (31049883965030003938225 : Int) * 5641731938095376615379889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH5) = N3.frac (31049883965030003938225) (62059051319049142769178779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62059051319049142769178779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558531461871442284922609011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62059051319049142769178779 + (31049883965030003938225 : Int) * 9) * (558531461871442284922609011 : Int) = (62338500274734412804622804 : Int) * 9 * 62059051319049142769178779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH5)) = N3.frac (62338500274734412804622804) (558531461871442284922609011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558531461871442284922609011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558531461871442284922609011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62338500274734412804622804 : Int) * 558531461871442284922609011 = (62338500274734412804622804 : Int) * 558531461871442284922609011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH5)) = q11EdgeS001G011082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 4 1 q11EdgeS001G011082P00LogH5 q11EdgeS001G011082P00LogH4 q11EdgeS001G011082P00LogH5_exact hBridge32
theorem q11EdgeS001G011082P00LogH3_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 3 3 = q11EdgeS001G011082P00LogH3 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH3 = N3.frac (3164634009271807491163069418364458706495882275560079) (22057593508098512205716411631275703484302499457058453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P00LogH4 = N3.frac (62338500274734412804622804) (558531461871442284922609011) := rfl
  have hInt19 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558531461871442284922609011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3151084786871216029388058804467957640614642779579779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31049883965030003938225 : Int) * (62338500274734412804622804 : Int) * (3151084786871216029388058804467957640614642779579779 : Int) = (1935603200084494539287230556643009411605642282900 : Int) * 5641731938095376615379889 * 558531461871442284922609011 := rfl
  have hBridge23 : ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH4) = N3.frac (1935603200084494539287230556643009411605642282900) (3151084786871216029388058804467957640614642779579779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3151084786871216029388058804467957640614642779579779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22057593508098512205716411631275703484302499457058453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3151084786871216029388058804467957640614642779579779 + (1935603200084494539287230556643009411605642282900 : Int) * 7) * (22057593508098512205716411631275703484302499457058453 : Int) = (3164634009271807491163069418364458706495882275560079 : Int) * 7 * 3151084786871216029388058804467957640614642779579779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH4)) = N3.frac (3164634009271807491163069418364458706495882275560079) (22057593508098512205716411631275703484302499457058453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22057593508098512205716411631275703484302499457058453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22057593508098512205716411631275703484302499457058453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3164634009271807491163069418364458706495882275560079 : Int) * 22057593508098512205716411631275703484302499457058453 = (3164634009271807491163069418364458706495882275560079 : Int) * 22057593508098512205716411631275703484302499457058453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH4)) = q11EdgeS001G011082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 3 2 q11EdgeS001G011082P00LogH4 q11EdgeS001G011082P00LogH3 q11EdgeS001G011082P00LogH4_exact hBridge32
theorem q11EdgeS001G011082P00LogH2_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 2 4 = q11EdgeS001G011082P00LogH2 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH2 = N3.frac (124934337366063003114649703960451543884887205119914536949144909380707034250592) (622215148860823082867504769959191333627311997341922537890868396602595368258585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P00LogH3 = N3.frac (3164634009271807491163069418364458706495882275560079) (22057593508098512205716411631275703484302499457058453) := rfl
  have hInt19 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22057593508098512205716411631275703484302499457058453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124443029772164616573500953991838266725462399468384507578173679320519073651717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31049883965030003938225 : Int) * (3164634009271807491163069418364458706495882275560079 : Int) * (124443029772164616573500953991838266725462399468384507578173679320519073651717 : Int) = (98261518779677308229749993722655431884961130306005874194246012037592119775 : Int) * 5641731938095376615379889 * 22057593508098512205716411631275703484302499457058453 := rfl
  have hBridge23 : ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH3) = N3.frac (98261518779677308229749993722655431884961130306005874194246012037592119775) (124443029772164616573500953991838266725462399468384507578173679320519073651717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124443029772164616573500953991838266725462399468384507578173679320519073651717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622215148860823082867504769959191333627311997341922537890868396602595368258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124443029772164616573500953991838266725462399468384507578173679320519073651717 + (98261518779677308229749993722655431884961130306005874194246012037592119775 : Int) * 5) * (622215148860823082867504769959191333627311997341922537890868396602595368258585 : Int) = (124934337366063003114649703960451543884887205119914536949144909380707034250592 : Int) * 5 * 124443029772164616573500953991838266725462399468384507578173679320519073651717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH3)) = N3.frac (124934337366063003114649703960451543884887205119914536949144909380707034250592) (622215148860823082867504769959191333627311997341922537890868396602595368258585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622215148860823082867504769959191333627311997341922537890868396602595368258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622215148860823082867504769959191333627311997341922537890868396602595368258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124934337366063003114649703960451543884887205119914536949144909380707034250592 : Int) * 622215148860823082867504769959191333627311997341922537890868396602595368258585 = (124934337366063003114649703960451543884887205119914536949144909380707034250592 : Int) * 622215148860823082867504769959191333627311997341922537890868396602595368258585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH3)) = q11EdgeS001G011082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 2 3 q11EdgeS001G011082P00LogH3 q11EdgeS001G011082P00LogH2 q11EdgeS001G011082P00LogH3_exact hBridge32
theorem q11EdgeS001G011082P00LogH1_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 1 5 = q11EdgeS001G011082P00LogH1 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH1 = N3.frac (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311) (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P00LogH2 = N3.frac (124934337366063003114649703960451543884887205119914536949144909380707034250592) (622215148860823082867504769959191333627311997341922537890868396602595368258585) := rfl
  have hInt19 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (622215148860823082867504769959191333627311997341922537890868396602595368258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31049883965030003938225 : Int) * (124934337366063003114649703960451543884887205119914536949144909380707034250592 : Int) * (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) = (775839335692833699545963912630106263788199392410465663040233072345059009393558857883951544307535840 : Int) * 5641731938095376615379889 * 622215148860823082867504769959191333627311997341922537890868396602595368258585 := rfl
  have hBridge23 : ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH2) = N3.frac (775839335692833699545963912630106263788199392410465663040233072345059009393558857883951544307535840) (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 + (775839335692833699545963912630106263788199392410465663040233072345059009393558857883951544307535840 : Int) * 3) * (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) = (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311 : Int) * 3 * 702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH2)) = N3.frac (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311) (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311 : Int) * 702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 = (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311 : Int) * 702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH2)) = q11EdgeS001G011082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 1 4 q11EdgeS001G011082P00LogH2 q11EdgeS001G011082P00LogH1 q11EdgeS001G011082P00LogH2_exact hBridge32
theorem q11EdgeS001G011082P00LogH0_exact : hsum (q11EdgeS001G011082P00LogY ^ 2) 0 6 = q11EdgeS001G011082P00LogH0 := by
  have hBridge1 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt2 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge6 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge8 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P00LogH0 = N3.frac (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132) (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P00LogH1 = N3.frac (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311) (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413) := rfl
  have hInt19 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31049883965030003938225 : Int) * (234800577848684478934056722945261374407823823498292559978815892291156983067432731387475660467118242311 : Int) * (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) = (7290530697123647340831914366681972473723245870118835304921962387100943819184208207857865334447651959946649933501069825237975 : Int) * 5641731938095376615379889 * 702074215538974935703532277097893804432106872317646282947326977656435772174117517588775126768432119413 := rfl
  have hBridge23 : ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH1) = N3.frac (7290530697123647340831914366681972473723245870118835304921962387100943819184208207857865334447651959946649933501069825237975) (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 + (7290530697123647340831914366681972473723245870118835304921962387100943819184208207857865334447651959946649933501069825237975 : Int) * 1) * (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) = (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132 : Int) * 1 * 3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH1)) = N3.frac (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132) (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132 : Int) * 3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 = (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132 : Int) * 3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P00LogY ^ 2) * q11EdgeS001G011082P00LogH1)) = q11EdgeS001G011082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 0 5 q11EdgeS001G011082P00LogH1 q11EdgeS001G011082P00LogH0 q11EdgeS001G011082P00LogH1_exact hBridge32
theorem q11EdgeS001G011082P00LogP0_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P00LogP0 := by
  have hBridge1 : q11EdgeS001G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P00LogP1_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P00LogP1 := by
  have hBridge1 : q11EdgeS001G011082P00LogP1 = N3.frac (31049883965030003938225) (5641731938095376615379889) := rfl
  have hBridge2 : q11EdgeS001G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt4 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge8 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge10 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31049883965030003938225 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 1 * 5641731938095376615379889 := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogP0 * (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31049883965030003938225 : Int) * 5641731938095376615379889 = (31049883965030003938225 : Int) * 5641731938095376615379889 := rfl
  have hBridge19 : (q11EdgeS001G011082P00LogP0 * (q11EdgeS001G011082P00LogY ^ 2)) = q11EdgeS001G011082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 0 q11EdgeS001G011082P00LogP0 q11EdgeS001G011082P00LogP1 q11EdgeS001G011082P00LogP0_exact hBridge19
theorem q11EdgeS001G011082P00LogP2_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P00LogP2 := by
  have hBridge1 : q11EdgeS001G011082P00LogP2 = N3.frac (964095294241827358825759456360559009616150625) (31829139261325414438263220247151087278935785652321) := rfl
  have hBridge2 : q11EdgeS001G011082P00LogP1 = N3.frac (31049883965030003938225) (5641731938095376615379889) := rfl
  have hBridge3 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt4 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge8 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge10 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge9.trans hBridge8
  have hInt11 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31829139261325414438263220247151087278935785652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31049883965030003938225 : Int) * (31049883965030003938225 : Int) * (31829139261325414438263220247151087278935785652321 : Int) = (964095294241827358825759456360559009616150625 : Int) * 5641731938095376615379889 * 5641731938095376615379889 := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogP1 * (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (964095294241827358825759456360559009616150625) (31829139261325414438263220247151087278935785652321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31829139261325414438263220247151087278935785652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31829139261325414438263220247151087278935785652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (964095294241827358825759456360559009616150625 : Int) * 31829139261325414438263220247151087278935785652321 = (964095294241827358825759456360559009616150625 : Int) * 31829139261325414438263220247151087278935785652321 := rfl
  have hBridge19 : (q11EdgeS001G011082P00LogP1 * (q11EdgeS001G011082P00LogY ^ 2)) = q11EdgeS001G011082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 1 q11EdgeS001G011082P00LogP1 q11EdgeS001G011082P00LogP2 q11EdgeS001G011082P00LogP1_exact hBridge19
theorem q11EdgeS001G011082P00LogP3_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P00LogP3 := by
  have hBridge1 : q11EdgeS001G011082P00LogP3 = N3.frac (29935047017440198796753694759282161446384147892063218289314795140625) (179571471532705074420636297246519865404707647140525984961289580549089572369) := rfl
  have hBridge2 : q11EdgeS001G011082P00LogP2 = N3.frac (964095294241827358825759456360559009616150625) (31829139261325414438263220247151087278935785652321) := rfl
  have hBridge3 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt4 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge8 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge10 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge9.trans hBridge8
  have hInt11 : (31829139261325414438263220247151087278935785652321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179571471532705074420636297246519865404707647140525984961289580549089572369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (964095294241827358825759456360559009616150625 : Int) * (31049883965030003938225 : Int) * (179571471532705074420636297246519865404707647140525984961289580549089572369 : Int) = (29935047017440198796753694759282161446384147892063218289314795140625 : Int) * 31829139261325414438263220247151087278935785652321 * 5641731938095376615379889 := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogP2 * (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (29935047017440198796753694759282161446384147892063218289314795140625) (179571471532705074420636297246519865404707647140525984961289580549089572369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179571471532705074420636297246519865404707647140525984961289580549089572369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179571471532705074420636297246519865404707647140525984961289580549089572369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29935047017440198796753694759282161446384147892063218289314795140625 : Int) * 179571471532705074420636297246519865404707647140525984961289580549089572369 = (29935047017440198796753694759282161446384147892063218289314795140625 : Int) * 179571471532705074420636297246519865404707647140525984961289580549089572369 := rfl
  have hBridge19 : (q11EdgeS001G011082P00LogP2 * (q11EdgeS001G011082P00LogY ^ 2)) = q11EdgeS001G011082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 2 q11EdgeS001G011082P00LogP2 q11EdgeS001G011082P00LogP3 q11EdgeS001G011082P00LogP2_exact hBridge19
theorem q11EdgeS001G011082P00LogP4_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P00LogP4 := by
  have hBridge1 : q11EdgeS001G011082P00LogP4 = N3.frac (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625) (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041) := rfl
  have hBridge2 : q11EdgeS001G011082P00LogP3 = N3.frac (29935047017440198796753694759282161446384147892063218289314795140625) (179571471532705074420636297246519865404707647140525984961289580549089572369) := rfl
  have hBridge3 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt4 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge8 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge10 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge9.trans hBridge8
  have hInt11 : (179571471532705074420636297246519865404707647140525984961289580549089572369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29935047017440198796753694759282161446384147892063218289314795140625 : Int) * (31049883965030003938225 : Int) * (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 : Int) = (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625 : Int) * 179571471532705074420636297246519865404707647140525984961289580549089572369 * 5641731938095376615379889 := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogP3 * (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625) (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625 : Int) * 1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 = (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625 : Int) * 1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 := rfl
  have hBridge19 : (q11EdgeS001G011082P00LogP3 * (q11EdgeS001G011082P00LogY ^ 2)) = q11EdgeS001G011082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 3 q11EdgeS001G011082P00LogP3 q11EdgeS001G011082P00LogP4 q11EdgeS001G011082P00LogP3_exact hBridge19
theorem q11EdgeS001G011082P00LogP5_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P00LogP5 := by
  have hBridge1 : q11EdgeS001G011082P00LogP5 = N3.frac (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625) (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449) := rfl
  have hBridge2 : q11EdgeS001G011082P00LogP4 = N3.frac (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625) (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041) := rfl
  have hBridge3 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt4 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge8 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge10 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge9.trans hBridge8
  have hInt11 : (1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (929479736379235673267208587183069236792722369081344058950662917243499398869102842687890625 : Int) * (31049883965030003938225 : Int) * (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 : Int) = (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625 : Int) * 1013094106116846949067146142998403758199288416042779629072621901380138199385450963331565839492687041 * 5641731938095376615379889 := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogP4 * (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625) (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625 : Int) * 5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 = (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625 : Int) * 5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 := rfl
  have hBridge19 : (q11EdgeS001G011082P00LogP4 * (q11EdgeS001G011082P00LogY ^ 2)) = q11EdgeS001G011082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 4 q11EdgeS001G011082P00LogP4 q11EdgeS001G011082P00LogP5 q11EdgeS001G011082P00LogP4_exact hBridge19
theorem q11EdgeS001G011082P00LogP6_exact : (q11EdgeS001G011082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P00LogP6 := by
  have hBridge1 : q11EdgeS001G011082P00LogP6 = N3.frac (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625) (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161) := rfl
  have hBridge2 : q11EdgeS001G011082P00LogP5 = N3.frac (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625) (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449) := rfl
  have hBridge3 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hInt4 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge8 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge10 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge9.trans hBridge8
  have hInt11 : (5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28860237962421944942927190943799311625343168652582263415751695537383780433924667732357145813414507488268056640625 : Int) * (31049883965030003938225 : Int) * (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 : Int) = (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625 : Int) * 5715605374775602079312716664821334243115817607639828637464245795708589734963981343543540593773067650077926480423983602318449 * 5641731938095376615379889 := rfl
  have hBridge15 : (q11EdgeS001G011082P00LogP5 * (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625) (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625 : Int) * 32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 = (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625 : Int) * 32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 := rfl
  have hBridge19 : (q11EdgeS001G011082P00LogP5 * (q11EdgeS001G011082P00LogY ^ 2)) = q11EdgeS001G011082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00LogY ^ 2) 5 q11EdgeS001G011082P00LogP5 q11EdgeS001G011082P00LogP6 q11EdgeS001G011082P00LogP5_exact hBridge19
def q11EdgeS001G011082P00LogPositive : QI := ⟨((1687684463131 : Rat) / 1099511627776), ((1687684463133 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P00LogPositive_exact : logPos q11EdgeS001G011082P00LogArgument q11EdgeS001G011082P00LogK = q11EdgeS001G011082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P00LogArgument q11EdgeS001G011082P00LogK q11EdgeS001G011082P00LogDown q11EdgeS001G011082P00LogUp q11EdgeS001G011082P00LogY q11EdgeS001G011082P00LogH0 q11EdgeS001G011082P00LogP6 q11EdgeS001G011082P00LogPositive
    q11EdgeS001G011082P00LogDown_exact q11EdgeS001G011082P00LogUp_exact q11EdgeS001G011082P00LogY_exact q11EdgeS001G011082P00LogH0_exact q11EdgeS001G011082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00LogDown = N3.frac (1275721400391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P00LogUp = N3.frac (159465175049) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G011082P00LogY = N3.frac (176209772615) (2375233028167) := rfl
  have hBridge7 : q11EdgeS001G011082P00LogH0 = N3.frac (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132) (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157) := rfl
  have hBridge8 : q11EdgeS001G011082P00LogP6 = N3.frac (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625) (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1275721400391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275721400390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2375233028167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375233028166 rfl
  have hInt15 : (0 : Int) * 2375233028167 ≤ (176209772615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176209772615 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G011082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176209772615 : Int) * (3968205055416615888304544563087866602952984847964520081067644298813153630149223279283531496819183533463949700867321706231923132 : Int) * (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) = (699236510504655359770940035332847496371797947595368429072530968327566915539656442561415725168698926201634820089628026139181003543878630180 : Int) * 2375233028167 * 3960914524719492240963712648721184630479261602094401245762722336426052686330039071075673631484735881504003050933820636406685157 := rfl
  have hBridge21 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0) = N3.frac (699236510504655359770940035332847496371797947595368429072530968327566915539656442561415725168698926201634820089628026139181003543878630180) (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (699236510504655359770940035332847496371797947595368429072530968327566915539656442561415725168698926201634820089628026139181003543878630180 : Int) * (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) = (1398473021009310719541880070665694992743595895190736858145061936655133831079312885122831450337397852403269640179256052278362007087757260360 : Int) * 1 * 9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) = N3.frac (1398473021009310719541880070665694992743595895190736858145061936655133831079312885122831450337397852403269640179256052278362007087757260360) (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76591558503590278237673989776324315639942044996050348633913633972719648013007223750010706854104544849987891753758132448861055603269891926800715122515865274958887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176209772615 : Int) * (896107039936355341644491134155819400801531473960908997452832534406031593511240953767125492870051292594969763766450749761811113525390625 : Int) * (76591558503590278237673989776324315639942044996050348633913633972719648013007223750010706854104544849987891753758132448861055603269891926800715122515865274958887 : Int) = (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * 2375233028167 * 32245913388421108929530961618597299603412341890978659605486168668501462857465570511936295194785066601245823376682214080830441303450588524371288272161 := rfl
  have hBridge31 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) = N3.frac (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375) (76591558503590278237673989776324315639942044996050348633913633972719648013007223750010706854104544849987891753758132448861055603269891926800715122515865274958887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2375233028167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176209772615 : Int) * (176209772615 : Int) * (5641731938095376615379889 : Int) = (31049883965030003938225 : Int) * 2375233028167 * 2375233028167 := rfl
  have hBridge36 : (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) = N3.frac (31049883965030003938225) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G011082P00LogY ^ 2) = (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogY) := pow_two q11EdgeS001G011082P00LogY
  have hBridge38 : (q11EdgeS001G011082P00LogY ^ 2) = N3.frac (31049883965030003938225) (5641731938095376615379889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5641731938095376615379889 - (31049883965030003938225 : Int) * 1) * (5641731938095376615379889 : Int) = (5610682054130346611441664 : Int) * 1 * 5641731938095376615379889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2)) = N3.frac (5610682054130346611441664) (5641731938095376615379889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76591558503590278237673989776324315639942044996050348633913633972719648013007223750010706854104544849987891753758132448861055603269891926800715122515865274958887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5641731938095376615379889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76170028549609490374994823193748695795408292386445295610820173576841228375302022192297997041579259701158310551120534457595152448765922237680976948648322858483712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5610682054130346611441664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * 5641731938095376615379889 * (76170028549609490374994823193748695795408292386445295610820173576841228375302022192297997041579259701158310551120534457595152448765922237680976948648322858483712 : Int) = (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * 76591558503590278237673989776324315639942044996050348633913633972719648013007223750010706854104544849987891753758132448861055603269891926800715122515865274958887 * (5610682054130346611441664 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))) = N3.frac (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375) (76170028549609490374994823193748695795408292386445295610820173576841228375302022192297997041579259701158310551120534457595152448765922237680976948648322858483712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76170028549609490374994823193748695795408292386445295610820173576841228375302022192297997041579259701158310551120534457595152448765922237680976948648322858483712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * (38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 : Int) = (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * 1 * 76170028549609490374994823193748695795408292386445295610820173576841228375302022192297997041579259701158310551120534457595152448765922237680976948648322858483712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2)))) = N3.frac (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375) (38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G011082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G011082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G011082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G011082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((159465175049 : Int) * 1099511627776 - (1275721400391 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G011082P00LogUp - q11EdgeS001G011082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275721400391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1275721400391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1275721400391 : Int) = (1 : Int) * 1099511627776 * (1275721400391 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G011082P00LogUp - q11EdgeS001G011082P00LogDown) / q11EdgeS001G011082P00LogDown) = N3.frac (1) (1275721400391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1398473021009310719541880070665694992743595895190736858145061936655133831079312885122831450337397852403269640179256052278362007087757260360 : Int) * 38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 - (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * 9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219) * (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) = (1307731247027028664536534742689634962979574925589890567638605370577656047502837968449891741384375743927572686073470360033724545166112880981030749869526047168299215 : Int) * 9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 * 38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) = N3.frac (1307731247027028664536534742689634962979574925589890567638605370577656047502837968449891741384375743927572686073470360033724545166112880981030749869526047168299215) (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G011082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1307731247027028664536534742689634962979574925589890567638605370577656047502837968449891741384375743927572686073470360033724545166112880981030749869526047168299215 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736) * (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 : Int) = (6439136319158460374692231933841041959644356841772508915563855086011376433748273706051914789973374356011337701463678068141581726052613983347816075548497260715523158259272203663387 : Int) * 8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogK : Rat) * L2.lo)) = N3.frac (6439136319158460374692231933841041959644356841772508915563855086011376433748273706051914789973374356011337701463678068141581726052613983347816075548497260715523158259272203663387) (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1398473021009310719541880070665694992743595895190736858145061936655133831079312885122831450337397852403269640179256052278362007087757260360 : Int) * 38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 + (157902817745885898823016422916980396594243409770417567839871235075360991177121877909780910760801542011546455366086552581125001724889033060302734375 : Int) * 9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219) * (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) = (1307731247027101615638333341974891196566962570533117108093919303493998068013442785227815571691970062708344176385879694496103677153405360731827648602799907031580465 : Int) * 9408095000860133131754900036984859709936755459636852500369728152714862450422383708766496021720882840062953253001945527327085871183681817219 * 38085014274804745187497411596874347897704146193222647805410086788420614187651011096148998520789629850579155275560267228797576224382961118840488474324161429241856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) = N3.frac (1307731247027101615638333341974891196566962570533117108093919303493998068013442785227815571691970062708344176385879694496103677153405360731827648602799907031580465) (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275721400391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1307731247027101615638333341974891196566962570533117108093919303493998068013442785227815571691970062708344176385879694496103677153405360731827648602799907031580465 : Int) * 1275721400391 + (1 : Int) * 8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736) * (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) = (1307731247033997822204111324041424462443715494334943482225544217333010558308793539845450141832218005349633613815352630227784986143569551982894115967292784628563761 : Int) * 8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 * 1275721400391 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogUp - q11EdgeS001G011082P00LogDown) / q11EdgeS001G011082P00LogDown)) = N3.frac (1307731247033997822204111324041424462443715494334943482225544217333010558308793539845450141832218005349633613815352630227784986143569551982894115967292784628563761) (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G011082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1307731247033997822204111324041424462443715494334943482225544217333010558308793539845450141832218005349633613815352630227784986143569551982894115967292784628563761 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736) * (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 : Int) = (6439136319161783528037898751480750140901969247979979267410396568124558203163201680510518040573491576197800945452901109287396626791695134576514732733780762100815617592280856627173 : Int) * 8797638297479896138311902078877974364369657770634431643049730048125161877347383563210418658302404495483784868654421729852240107832464018452152837568881290154868736 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogUp - q11EdgeS001G011082P00LogDown) / q11EdgeS001G011082P00LogDown)) + ((q11EdgeS001G011082P00LogK : Rat) * L2.hi)) = N3.frac (6439136319161783528037898751480750140901969247979979267410396568124558203163201680510518040573491576197800945452901109287396626791695134576514732733780762100815617592280856627173) (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687684463131 : Int) * 4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 ≤ (6439136319158460374692231933841041959644356841772508915563855086011376433748273706051914789973374356011337701463678068141581726052613983347816075548497260715523158259272203663387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168118115780669373838408266405246828705251024241816752389874385544032450368058597988928212322294425358659538423172813670839870010431275262636862916031356468839295001230743437312 rfl
  have hInt114 : (6439136319158460374692231933841041959644356841772508915563855086011376433748273706051914789973374356011337701463678068141581726052613983347816075548497260715523158259272203663387 : Int) * 1099511627776 < ((1687684463131 : Int)+1) * 4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3026922728888623142065017941555823405769721591302708223887348270765649383541635865364428462969913528801928186574548729570775476818250679336816508880043172299160704998769256562687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogK : Rat) * L2.lo))) = N3.frac (1687684463131) 1099511627776 := root129_rdn_cert (1687684463131 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687684463133 : Int)-1) * 4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 < (6439136319161783528037898751480750140901969247979979267410396568124558203163201680510518040573491576197800945452901109287396626791695134576514732733780762100815617592280856627173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626923015554759917120274726626048134698131738747564130284727285209698967235776529335305160656494110182145585185416952052206569208232328639644531299619734755466562706662383157247 rfl
  have hInt118 : (6439136319161783528037898751480750140901969247979979267410396568124558203163201680510518040573491576197800945452901109287396626791695134576514732733780762100815617592280856627173 : Int) * 1099511627776 ≤ (1687684463133 : Int) * 4195040844669292515903426207961070234474972615544524976277222656309681833909694463353356675292207954160587724997721543241615346828681954599453371796074528768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3568117829114532598783151481335022099776840876796960845992495371099982866673917934018051514635713843978442139812304591189408777620449625959808840496454794012533437293337616842752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogUp - q11EdgeS001G011082P00LogDown) / q11EdgeS001G011082P00LogDown)) + ((q11EdgeS001G011082P00LogK : Rat) * L2.hi))) = N3.frac (1687684463133) 1099511627776 := root129_rup_cert (1687684463133 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G011082P00LogPositive.lo = N3.frac (1687684463131) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G011082P00LogPositive.hi = N3.frac (1687684463133) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687684463131 : Int) * 1099511627776 = (1687684463131 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogK : Rat) * L2.lo))) = q11EdgeS001G011082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687684463133 : Int) * 1099511627776 = (1687684463133 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P00LogY * q11EdgeS001G011082P00LogP6) / ((1 : Rat) - (q11EdgeS001G011082P00LogY ^ 2))))) + ((q11EdgeS001G011082P00LogUp - q11EdgeS001G011082P00LogDown) / q11EdgeS001G011082P00LogDown)) + ((q11EdgeS001G011082P00LogK : Rat) * L2.hi))) = q11EdgeS001G011082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G011082P00LogValue : QI := ⟨((1687684463131 : Rat) / 1099511627776), ((1687684463133 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P00LogValue_exact : logI q11EdgeS001G011082P00LogArgument = q11EdgeS001G011082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P00LogArgument q11EdgeS001G011082P00LogK q11EdgeS001G011082P00LogPositive q11EdgeS001G011082P00LogValue q11EdgeS001G011082P00LogK_exact q11EdgeS001G011082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00LogArgument = N3.frac (116388905236772655517750950530414028641151841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (116388905236772655517750950530414028641151841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116388905236772655517750950530414028641151840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P00LogPositive.lo = N3.frac (1687684463131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082P00LogPositive.hi = N3.frac (1687684463133) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082P00LogValue.lo = N3.frac (1687684463131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082P00LogValue.hi = N3.frac (1687684463133) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687684463131 : Int) * 1099511627776 = (1687684463131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082P00LogPositive.lo = q11EdgeS001G011082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687684463133 : Int) * 1099511627776 = (1687684463133 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082P00LogPositive.hi = q11EdgeS001G011082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P00AtanMagnitude : Rat := ((10778874688641748803279 : Rat) / 452510423450000000000)
def q11EdgeS001G011082P00AtanReduced : Rat := ((452510423450000000000 : Rat) / 10778874688641748803279)
def q11EdgeS001G011082P00AtanRatio : Rat := ((452510423450000000000 : Rat) / 10778874688641748803279)
def q11EdgeS001G011082P00AtanDown : Rat := ((46158851145 : Rat) / 1099511627776)
def q11EdgeS001G011082P00AtanUp : Rat := ((23079425573 : Rat) / 549755813888)
def q11EdgeS001G011082P00AtanIndex : Nat := 0
theorem q11EdgeS001G011082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P00AtanArgument = q11EdgeS001G011082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P00AtanArgument = N3.frac (10778874688641748803279) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (10778874688641748803279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10778874688641748803279 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P00AtanMagnitude = N3.frac (10778874688641748803279) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10778874688641748803279 : Int) * 452510423450000000000 = (10778874688641748803279 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P00AtanArgument = q11EdgeS001G011082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P00AtanMagnitude = q11EdgeS001G011082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P00AtanMagnitude = N3.frac (10778874688641748803279) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (10778874688641748803279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10326364265191748803278 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (10778874688641748803279 : Int) = (452510423450000000000 : Int) * 1 * (10778874688641748803279 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P00AtanMagnitude) = N3.frac (452510423450000000000) (10778874688641748803279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P00AtanReduced = N3.frac (452510423450000000000) (10778874688641748803279) := rfl
  have hInt14 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 10778874688641748803279 = (452510423450000000000 : Int) * 10778874688641748803279 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P00AtanMagnitude) = q11EdgeS001G011082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P00AtanIndex_exact : atIdx q11EdgeS001G011082P00AtanReduced = q11EdgeS001G011082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P00AtanReduced = N3.frac (452510423450000000000) (10778874688641748803279) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10778874688641748803279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10778874688641748803278 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 10778874688641748803279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7158791301041748803278 rfl
  have hBridge13 : q11EdgeS001G011082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P00AtanIndex]
theorem q11EdgeS001G011082P00AtanRatio_exact : (q11EdgeS001G011082P00AtanReduced - (q11EdgeS001G011082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P00AtanReduced * ((q11EdgeS001G011082P00AtanIndex : Rat) / 4)) = q11EdgeS001G011082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P00AtanReduced = N3.frac (452510423450000000000) (10778874688641748803279) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 10778874688641748803279) * (10778874688641748803279 : Int) = (452510423450000000000 : Int) * 10778874688641748803279 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P00AtanReduced - ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (10778874688641748803279) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10778874688641748803279 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P00AtanReduced * ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P00AtanReduced * ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (10778874688641748803279 : Int) = (452510423450000000000 : Int) * 10778874688641748803279 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P00AtanReduced - ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P00AtanReduced * ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (10778874688641748803279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P00AtanRatio = N3.frac (452510423450000000000) (10778874688641748803279) := rfl
  have hInt35 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10778874688641748803279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 10778874688641748803279 = (452510423450000000000 : Int) * 10778874688641748803279 := rfl
  have hBridge38 : ((q11EdgeS001G011082P00AtanReduced - ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P00AtanReduced * ((q11EdgeS001G011082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P00AtanDown_exact : rdn q11EdgeS001G011082P00AtanRatio = q11EdgeS001G011082P00AtanDown := by
  have hBridge1 : q11EdgeS001G011082P00AtanRatio = N3.frac (452510423450000000000) (10778874688641748803279) := rfl
  have hInt2 : 0 < (10778874688641748803279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46158851145 : Int) * 10778874688641748803279 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9493836504162751095545 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((46158851145 : Int)+1) * 10778874688641748803279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285038184478997707733 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P00AtanRatio) = N3.frac (46158851145) 1099511627776 := root129_rdn_cert (46158851145 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46158851145 : Int) * 1099511627776 = (46158851145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P00AtanRatio) = q11EdgeS001G011082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P00AtanUp_exact : rup q11EdgeS001G011082P00AtanRatio = q11EdgeS001G011082P00AtanUp := by
  have hBridge1 : q11EdgeS001G011082P00AtanRatio = N3.frac (452510423450000000000) (10778874688641748803279) := rfl
  have hInt2 : 0 < (10778874688641748803279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46158851146 : Int)-1) * 10778874688641748803279 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9493836504162751095544 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (46158851146 : Int) * 10778874688641748803279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1285038184478997707734 rfl
  have hBridge5 : (rup q11EdgeS001G011082P00AtanRatio) = N3.frac (46158851146) 1099511627776 := root129_rup_cert (46158851146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P00AtanUp = N3.frac (23079425573) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46158851146 : Int) * 549755813888 = (23079425573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P00AtanRatio) = q11EdgeS001G011082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P00AtanH0 : Rat := ((18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907 : Rat) / (7 * 2 ^ 400))
def q11EdgeS001G011082P00AtanH1 : Rat := ((14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727 : Rat) / (21 * 2 ^ 320))
def q11EdgeS001G011082P00AtanH2 : Rat := ((12352381099292159179346644405838374159455579943601910370891705780816420807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G011082P00AtanH3 : Rat := ((1459501137732283324162462075200525928647647306901 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G011082P00AtanH4 : Rat := ((1207182569082698591951701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G011082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P00AtanP1 : Rat := ((2130639539026267811025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082P00AtanP2 : Rat := ((4539624845262066994546380232846045111550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082P00AtanP3 : Rat := ((9672304187661362763007153935843444236001622636070711862220640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082P00AtanP4 : Rat := ((20608193735720645704063133529320155383476525023746082418521285065268709499791937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082P00AtanP5 : Rat := ((43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082P00AtanP6 : Rat := ((93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082P00AtanH6_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 6 0 = q11EdgeS001G011082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P00AtanH5_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 5 1 = q11EdgeS001G011082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2130639539026267811025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH6)) = q11EdgeS001G011082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P00AtanDown ^ 2) 5 0 q11EdgeS001G011082P00AtanH6 q11EdgeS001G011082P00AtanH5 q11EdgeS001G011082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_053eff5146b5c392 : q11EdgeS001G011082P00AtanH4 = N3.frac (1207182569082698591951701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanH4_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 4 2 = q11EdgeS001G011082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH4 = N3.frac (1207182569082698591951701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_053eff5146b5c392
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2130639539026267811025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-193694503547842528275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH5) = N3.frac (-193694503547842528275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-193694503547842528275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207182569082698591951701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH5)) = N3.frac (1207182569082698591951701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207182569082698591951701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207182569082698591951701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH5)) = q11EdgeS001G011082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P00AtanDown ^ 2) 4 1 q11EdgeS001G011082P00AtanH5 q11EdgeS001G011082P00AtanH4 q11EdgeS001G011082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b82b8509677b7cdb : q11EdgeS001G011082P00AtanH3 = N3.frac (1459501137732283324162462075200525928647647306901) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanH3_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 3 3 = q11EdgeS001G011082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH3 = N3.frac (1459501137732283324162462075200525928647647306901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b82b8509677b7cdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P00AtanH4 = N3.frac (1207182569082698591951701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_053eff5146b5c392
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2130639539026267811025 : Int) * (1207182569082698591951701 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-285785656945656291603251073679584429755033725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH4) = N3.frac (-285785656945656291603251073679584429755033725) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-285785656945656291603251073679584429755033725 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1459501137732283324162462075200525928647647306901 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH4)) = N3.frac (1459501137732283324162462075200525928647647306901) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1459501137732283324162462075200525928647647306901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1459501137732283324162462075200525928647647306901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH4)) = q11EdgeS001G011082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P00AtanDown ^ 2) 3 2 q11EdgeS001G011082P00AtanH4 q11EdgeS001G011082P00AtanH3 q11EdgeS001G011082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1f72eb35eb31fbd : q11EdgeS001G011082P00AtanH2 = N3.frac (12352381099292159179346644405838374159455579943601910370891705780816420807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanH2_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 2 4 = q11EdgeS001G011082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH2 = N3.frac (12352381099292159179346644405838374159455579943601910370891705780816420807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1f72eb35eb31fbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P00AtanH3 = N3.frac (1459501137732283324162462075200525928647647306901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b82b8509677b7cdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2130639539026267811025 : Int) * (1459501137732283324162462075200525928647647306901 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-3109670831306225547287619872411090267361466905484467191907525646383525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH3) = N3.frac (-3109670831306225547287619872411090267361466905484467191907525646383525) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-3109670831306225547287619872411090267361466905484467191907525646383525 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12352381099292159179346644405838374159455579943601910370891705780816420807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH3)) = N3.frac (12352381099292159179346644405838374159455579943601910370891705780816420807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12352381099292159179346644405838374159455579943601910370891705780816420807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12352381099292159179346644405838374159455579943601910370891705780816420807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH3)) = q11EdgeS001G011082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P00AtanDown ^ 2) 2 3 q11EdgeS001G011082P00AtanH3 q11EdgeS001G011082P00AtanH2 q11EdgeS001G011082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ad2e2f36b7518af : q11EdgeS001G011082P00AtanH1 = N3.frac (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanH1_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 1 5 = q11EdgeS001G011082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH1 = N3.frac (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ad2e2f36b7518af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P00AtanH2 = N3.frac (12352381099292159179346644405838374159455579943601910370891705780816420807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1f72eb35eb31fbd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2130639539026267811025 : Int) * (12352381099292159179346644405838374159455579943601910370891705780816420807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-5263694314254525854524548191327939833166477032225488540599267632642780972009374756995030799435 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH2) = N3.frac (-5263694314254525854524548191327939833166477032225488540599267632642780972009374756995030799435) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-5263694314254525854524548191327939833166477032225488540599267632642780972009374756995030799435 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH2)) = N3.frac (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH2)) = q11EdgeS001G011082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P00AtanDown ^ 2) 1 4 q11EdgeS001G011082P00AtanH2 q11EdgeS001G011082P00AtanH1 q11EdgeS001G011082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_130a52608a9712f8 : q11EdgeS001G011082P00AtanH0 = N3.frac (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanH0_exact : hsum (-q11EdgeS001G011082P00AtanDown ^ 2) 0 6 = q11EdgeS001G011082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge8 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (-2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P00AtanH0 = N3.frac (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_130a52608a9712f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P00AtanH1 = N3.frac (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ad2e2f36b7518af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2130639539026267811025 : Int) * (14936118168503606999201578298612880982719432225399892924007493451857609737548455725889749516157727 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-10607827976460796222037782003304949153704300740117554095516262491064826609509824441921922985240007882280956452309846725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH1) = N3.frac (-10607827976460796222037782003304949153704300740117554095516262491064826609509824441921922985240007882280956452309846725) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-10607827976460796222037782003304949153704300740117554095516262491064826609509824441921922985240007882280956452309846725 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH1)) = N3.frac (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P00AtanDown ^ 2)) * q11EdgeS001G011082P00AtanH1)) = q11EdgeS001G011082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P00AtanDown ^ 2) 0 5 q11EdgeS001G011082P00AtanH1 q11EdgeS001G011082P00AtanH0 q11EdgeS001G011082P00AtanH1_exact hBridge33
theorem q11EdgeS001G011082P00AtanP0_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2212b3417c70dcde : q11EdgeS001G011082P00AtanP1 = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanP1_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP1 = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2212b3417c70dcde
  have hBridge2 : q11EdgeS001G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge10 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2130639539026267811025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00AtanP0 * (q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2130639539026267811025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2130639539026267811025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P00AtanP0 * (q11EdgeS001G011082P00AtanDown ^ 2)) = q11EdgeS001G011082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00AtanDown ^ 2) 0 q11EdgeS001G011082P00AtanP0 q11EdgeS001G011082P00AtanP1 q11EdgeS001G011082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_585dc7ba14b67167 : q11EdgeS001G011082P00AtanP2 = N3.frac (4539624845262066994546380232846045111550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanP2_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP2 = N3.frac (4539624845262066994546380232846045111550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_585dc7ba14b67167
  have hBridge2 : q11EdgeS001G011082P00AtanP1 = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2212b3417c70dcde
  have hBridge3 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge10 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2130639539026267811025 : Int) * (2130639539026267811025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4539624845262066994546380232846045111550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00AtanP1 * (q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (4539624845262066994546380232846045111550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4539624845262066994546380232846045111550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4539624845262066994546380232846045111550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P00AtanP1 * (q11EdgeS001G011082P00AtanDown ^ 2)) = q11EdgeS001G011082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00AtanDown ^ 2) 1 q11EdgeS001G011082P00AtanP1 q11EdgeS001G011082P00AtanP2 q11EdgeS001G011082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_833ebf8cf5a7841e : q11EdgeS001G011082P00AtanP3 = N3.frac (9672304187661362763007153935843444236001622636070711862220640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanP3_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP3 = N3.frac (9672304187661362763007153935843444236001622636070711862220640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_833ebf8cf5a7841e
  have hBridge2 : q11EdgeS001G011082P00AtanP2 = N3.frac (4539624845262066994546380232846045111550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_585dc7ba14b67167
  have hBridge3 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge10 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4539624845262066994546380232846045111550625 : Int) * (2130639539026267811025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9672304187661362763007153935843444236001622636070711862220640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00AtanP2 * (q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (9672304187661362763007153935843444236001622636070711862220640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9672304187661362763007153935843444236001622636070711862220640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9672304187661362763007153935843444236001622636070711862220640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P00AtanP2 * (q11EdgeS001G011082P00AtanDown ^ 2)) = q11EdgeS001G011082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00AtanDown ^ 2) 2 q11EdgeS001G011082P00AtanP2 q11EdgeS001G011082P00AtanP3 q11EdgeS001G011082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_366c4b8ffdf82013 : q11EdgeS001G011082P00AtanP4 = N3.frac (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanP4_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP4 = N3.frac (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_366c4b8ffdf82013
  have hBridge2 : q11EdgeS001G011082P00AtanP3 = N3.frac (9672304187661362763007153935843444236001622636070711862220640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_833ebf8cf5a7841e
  have hBridge3 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge10 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9672304187661362763007153935843444236001622636070711862220640625 : Int) * (2130639539026267811025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00AtanP3 * (q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P00AtanP3 * (q11EdgeS001G011082P00AtanDown ^ 2)) = q11EdgeS001G011082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00AtanDown ^ 2) 3 q11EdgeS001G011082P00AtanP3 q11EdgeS001G011082P00AtanP4 q11EdgeS001G011082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b70b2b36c196c116 : q11EdgeS001G011082P00AtanP5 = N3.frac (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanP5_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP5 = N3.frac (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b70b2b36c196c116
  have hBridge2 : q11EdgeS001G011082P00AtanP4 = N3.frac (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_366c4b8ffdf82013
  have hBridge3 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge10 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20608193735720645704063133529320155383476525023746082418521285065268709499791937890625 : Int) * (2130639539026267811025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00AtanP4 * (q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P00AtanP4 * (q11EdgeS001G011082P00AtanDown ^ 2)) = q11EdgeS001G011082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00AtanDown ^ 2) 4 q11EdgeS001G011082P00AtanP4 q11EdgeS001G011082P00AtanP5 q11EdgeS001G011082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72f12bb848f7620c : q11EdgeS001G011082P00AtanP6 = N3.frac (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanP6_exact : (q11EdgeS001G011082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P00AtanP6 = N3.frac (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72f12bb848f7620c
  have hBridge2 : q11EdgeS001G011082P00AtanP5 = N3.frac (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b70b2b36c196c116
  have hBridge3 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46158851145 : Int) * (46158851145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2130639539026267811025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P00AtanDown ^ 2) = (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanDown) := pow_two q11EdgeS001G011082P00AtanDown
  have hBridge10 : (q11EdgeS001G011082P00AtanDown ^ 2) = N3.frac (2130639539026267811025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43908632401239856534303903963351447315876314632253114864101641603705500195796248395184039323204474619140625 : Int) * (2130639539026267811025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P00AtanP5 * (q11EdgeS001G011082P00AtanDown ^ 2)) = N3.frac (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P00AtanP5 * (q11EdgeS001G011082P00AtanDown ^ 2)) = q11EdgeS001G011082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P00AtanDown ^ 2) 5 q11EdgeS001G011082P00AtanP5 q11EdgeS001G011082P00AtanP6 q11EdgeS001G011082P00AtanP5_exact hBridge19
def q11EdgeS001G011082P00AtanSeries : QI := ⟨((13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Rat) / (91 * 2 ^ 520)), ((13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS001G011082P00AtanShifted : QI := ⟨((13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Rat) / (91 * 2 ^ 520)), ((13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS001G011082P00AtanPositive : QI := ⟨((45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993 : Rat) / (8678436279296875 * 2 ^ 520)), ((45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G011082P00AtanValue : QI := ⟨((1680977063545 : Rat) / 1099511627776), ((1680977063547 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_19c99ddb0f7897d1 : q11EdgeS001G011082P00AtanSeries.lo = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9389d0807f5cc76 : q11EdgeS001G011082P00AtanSeries.hi = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanSeries_exact : atser q11EdgeS001G011082P00AtanRatio = q11EdgeS001G011082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P00AtanRatio q11EdgeS001G011082P00AtanDown q11EdgeS001G011082P00AtanUp q11EdgeS001G011082P00AtanH0 q11EdgeS001G011082P00AtanP6 q11EdgeS001G011082P00AtanSeries
    q11EdgeS001G011082P00AtanDown_exact q11EdgeS001G011082P00AtanUp_exact q11EdgeS001G011082P00AtanH0_exact q11EdgeS001G011082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00AtanDown = N3.frac (46158851145) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P00AtanUp = N3.frac (23079425573) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G011082P00AtanH0 = N3.frac (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_130a52608a9712f8
  have hBridge7 : q11EdgeS001G011082P00AtanP6 = N3.frac (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72f12bb848f7620c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46158851145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46158851145 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (46158851145 : Int) * (18065141318631899331369396422017778171154236249064447035719099233293468527508378537965595549975724812169041247356922606907 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (833866169040118856285304998452414223145938723856728956233494399543076841862001582674266656122603889968393859514113315297505561858515 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanH0) = N3.frac (833866169040118856285304998452414223145938723856728956233494399543076841862001582674266656122603889968393859514113315297505561858515) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46158851145 : Int) * (93553468298651534612957368153516606983310562732836413700397036506880148106974142437540687715998907670301085862901869785400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) = N3.frac (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) / (13 : Rat)) = N3.frac (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((833866169040118856285304998452414223145938723856728956233494399543076841862001582674266656122603889968393859514113315297505561858515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanH0) - ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) / (13 : Rat))) = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((833866169040118856285304998452414223145938723856728956233494399543076841862001582674266656122603889968393859514113315297505561858515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4318320617295932590425314344829136570028099764491180423632265435520211524825372977138468064163723614136026559677551285166469725084228515625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (13105070444124575927527843395767926906057718154461234441838163070641134261374365468431405357102679099387913071674237733333109874071340906406964546168512561695 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanH0) + ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) / (13 : Rat))) = N3.frac (13105070444124575927527843395767926906057718154461234441838163070641134261374365468431405357102679099387913071674237733333109874071340906406964546168512561695) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23079425573 : Int) * 1099511627776 - (46158851145 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082P00AtanUp - q11EdgeS001G011082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((13105070444124575927527843395767926906057718154461234441838163070641134261374365468431405357102679099387913071674237733333109874071340906406964546168512561695 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanH0) + ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P00AtanUp - q11EdgeS001G011082P00AtanDown)) = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P00AtanSeries.lo = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c99ddb0f7897d1
  have hBridge52 : q11EdgeS001G011082P00AtanSeries.hi = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9389d0807f5cc76
  have hInt53 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanH0) - ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) / (13 : Rat))) = q11EdgeS001G011082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanH0) + ((q11EdgeS001G011082P00AtanDown * q11EdgeS001G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P00AtanUp - q11EdgeS001G011082P00AtanDown)) = q11EdgeS001G011082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57b32d4d6b83076c : q11EdgeS001G011082P00AtanShifted.lo = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90017c43e7b71127 : q11EdgeS001G011082P00AtanShifted.hi = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanShifted_exact : atanS q11EdgeS001G011082P00AtanReduced = q11EdgeS001G011082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P00AtanReduced q11EdgeS001G011082P00AtanRatio q11EdgeS001G011082P00AtanIndex q11EdgeS001G011082P00AtanSeries q11EdgeS001G011082P00AtanShifted
    q11EdgeS001G011082P00AtanIndex_exact q11EdgeS001G011082P00AtanRatio_exact q11EdgeS001G011082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00AtanSeries.lo = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c99ddb0f7897d1
  have hBridge5 : q11EdgeS001G011082P00AtanSeries.hi = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9389d0807f5cc76
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P00AtanSeries.lo) = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P00AtanSeries.hi) = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P00AtanShifted.lo = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b32d4d6b83076c
  have hBridge17 : q11EdgeS001G011082P00AtanShifted.hi = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90017c43e7b71127
  have hInt18 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P00AtanSeries.lo) = q11EdgeS001G011082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P00AtanSeries.hi) = q11EdgeS001G011082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5d40827a758e7cd0 : q11EdgeS001G011082P00AtanPositive.lo = N3.frac (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecead50b47ebc2ea : q11EdgeS001G011082P00AtanPositive.hi = N3.frac (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P00AtanPositive_exact : atanP q11EdgeS001G011082P00AtanMagnitude = q11EdgeS001G011082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P00AtanMagnitude q11EdgeS001G011082P00AtanReduced q11EdgeS001G011082P00AtanShifted q11EdgeS001G011082P00AtanPositive
    q11EdgeS001G011082P00AtanReduced_exact q11EdgeS001G011082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00AtanMagnitude = N3.frac (10778874688641748803279) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (10778874688641748803279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10326364265191748803278 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P00AtanShifted.lo = N3.frac (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b32d4d6b83076c
  have hBridge24 : q11EdgeS001G011082P00AtanShifted.hi = N3.frac (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90017c43e7b71127
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (13105070444408655045606598688823652253968896288284356872820675445369317544700274296664004028533626954766690841049781984065157876754826672193779780131384967711 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993 : Int) * 100000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P00AtanShifted.hi) = N3.frac (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (13105070444124575867071354753624870640103317326853322461444766367764608330522649371148444009547457419449360173382107135428738038585622914076388394989313342945 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351 : Int) * 200000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P00AtanShifted.lo) = N3.frac (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P00AtanPositive.lo = N3.frac (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d40827a758e7cd0
  have hBridge46 : q11EdgeS001G011082P00AtanPositive.hi = N3.frac (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecead50b47ebc2ea
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P00AtanShifted.hi) = q11EdgeS001G011082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P00AtanShifted.lo) = q11EdgeS001G011082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P00AtanValue_exact : atanI q11EdgeS001G011082P00AtanArgument = q11EdgeS001G011082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P00AtanArgument q11EdgeS001G011082P00AtanMagnitude q11EdgeS001G011082P00AtanPositive q11EdgeS001G011082P00AtanValue
    q11EdgeS001G011082P00AtanMagnitude_exact q11EdgeS001G011082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00AtanArgument = N3.frac (10778874688641748803279) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (10778874688641748803279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10778874688641748803279 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P00AtanPositive.lo = N3.frac (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d40827a758e7cd0
  have hBridge10 : q11EdgeS001G011082P00AtanPositive.hi = N3.frac (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecead50b47ebc2ea
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1680977063545 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2617357752915664915534613875269060624862006095306338514723661534301061360292177901708895829296767408388942548186366651661483185994732899162482306710160662627401502522605568 rfl
  have hInt13 : (45540855571985660136995043738848401591371818650431407884461211785263071130701920754790746112405300227486085299993882223790246202354315789347961012887944284628866837613374993 : Int) * 1099511627776 < ((1680977063545 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27170496778939226101585412365862091660309436523685551069574289915373756186990360547728862010868960421684126277374429994522393848572824177622807294353160937372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P00AtanPositive.lo) = N3.frac (1680977063545) 1099511627776 := root129_rdn_cert (1680977063545 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1680977063547 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2617364255998430479286698922512842525611137033461947732459032426045470045820913635557467135234652770527483131260947975348866721082135613470474815390070615210893466849509375 rfl
  have hInt17 : (45540855572012752038783467792315054969288532497899026003539343042166463082722076219199646477587140770009966543310356733972984959393458937133227568427266866991362316380410351 : Int) * 1099511627776 ≤ (1680977063547 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27170490275856460537833327318618309759560305585529941851838919023629347501461624813880290704931075059545585694299848670835010313485421463314814785673250984789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G011082P00AtanPositive.hi) = N3.frac (1680977063547) 1099511627776 := root129_rup_cert (1680977063547 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P00AtanValue.lo = N3.frac (1680977063545) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G011082P00AtanValue.hi = N3.frac (1680977063547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680977063545 : Int) * 1099511627776 = (1680977063545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P00AtanPositive.lo) = q11EdgeS001G011082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680977063547 : Int) * 1099511627776 = (1680977063547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P00AtanPositive.hi) = q11EdgeS001G011082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P00 : EV := ⟨⟨((-199205739651 : Rat) / 549755813888), ((-398411479299 : Rat) / 1099511627776)⟩, ⟨((1687684463131 : Rat) / 2199023255552), ((1687684463133 : Rat) / 2199023255552)⟩, ⟨((1680977063545 : Rat) / 1099511627776), ((1680977063547 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G011082P00AtU_exact : edge q11EdgeS001G011082P00U q11EdgeS001G011082Y = q11EdgeS001G011082P00 := by
  refine q11Edge082_exact q11EdgeS001G011082P00U q11EdgeS001G011082Y q11EdgeS001G011082P00LogArgument q11EdgeS001G011082P00AtanArgument q11EdgeS001G011082P00LogValue q11EdgeS001G011082P00AtanValue q11EdgeS001G011082P00
    q11EdgeS001G011082P00LogArgument_exact q11EdgeS001G011082P00AtanArgument_exact q11EdgeS001G011082P00LogValue_exact q11EdgeS001G011082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P00U = N3.frac (10778874688641748803279) (5007809373708773605000) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (10778874688641748803279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10778874688641748803279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P00LogValue.lo = N3.frac (1687684463131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082P00LogValue.hi = N3.frac (1687684463133) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687684463131 : Int) * (2199023255552 : Int) = (1687684463131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) = N3.frac (1687684463131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687684463133 : Int) * (2199023255552 : Int) = (1687684463133 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) = N3.frac (1687684463133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P00AtanValue.lo = N3.frac (1680977063545) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G011082P00AtanValue.hi = N3.frac (1680977063547) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687684463131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511338792421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511338792421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10778874688641748803279 : Int) * (-511338792421 : Int) * (11012289272156889529212427304960000 : Int) = (-5511656766947354197754305745148459 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5511656766947354197754305745148459) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (1680977063545 : Int) * (8603350993872569944697208832 : Int) = (1188530691928883606453515625 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.lo) = N3.frac (1188530691928883606453515625) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5511656766947354197754305745148459 : Int) * 8603350993872569944697208832 + (1188530691928883606453515625 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (-3990337481278383181493805745148459 : Int) * 11012289272156889529212427304960000 * 8603350993872569944697208832 := rfl
  have hBridge57 : ((q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.lo)) = N3.frac (-3990337481278383181493805745148459) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687684463133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511338792419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511338792419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10778874688641748803279 : Int) * (-511338792419 : Int) * (11012289272156889529212427304960000 : Int) = (-5511656766925796448377022247541901 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5511656766925796448377022247541901) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (1680977063547 : Int) * (8603350993872569944697208832 : Int) = (1188530691930297701526796875 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.hi) = N3.frac (1188530691930297701526796875) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5511656766925796448377022247541901 : Int) * 8603350993872569944697208832 + (1188530691930297701526796875 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (-3990337481255015390422722247541901 : Int) * 11012289272156889529212427304960000 * 8603350993872569944697208832 := rfl
  have hBridge77 : ((q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.hi)) = N3.frac (-3990337481255015390422722247541901) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-398411479302 : Int) * 11012289272156889529212427304960000 ≤ (-3990337481278383181493805745148459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5592220278801511461927912069922816 rfl
  have hInt80 : (-3990337481278383181493805745148459 : Int) * 1099511627776 < ((-398411479302 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5420068993355378067284515235037183 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.lo))) = N3.frac (-398411479302) 1099511627776 := root129_rdn_cert (-398411479302 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-398411479299 : Int)-1) * 11012289272156889529212427304960000 < (-3990337481255015390422722247541901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9260799732584227380901044052557823 rfl
  have hInt84 : (-3990337481255015390422722247541901 : Int) * 1099511627776 ≤ (-398411479299 : Int) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751489539572662148311383252402176 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.hi))) = N3.frac (-398411479299) 1099511627776 := root129_rup_cert (-398411479299 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P00.g.lo = N3.frac (-199205739651) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-398411479302 : Int) * 549755813888 = (-199205739651 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.lo))) = q11EdgeS001G011082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P00.g.hi = N3.frac (-398411479299) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-398411479299 : Int) * 1099511627776 = (-398411479299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P00AtanValue.hi))) = q11EdgeS001G011082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P00.l.lo = N3.frac (1687684463131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687684463131 : Int) * 2199023255552 = (1687684463131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.lo) = q11EdgeS001G011082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P00.l.hi = N3.frac (1687684463133) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687684463133 : Int) * 2199023255552 = (1687684463133 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P00LogValue.hi) = q11EdgeS001G011082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P00.a.lo = N3.frac (1680977063545) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680977063545 : Int) * 1099511627776 = (1680977063545 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G011082P00AtanValue.lo = q11EdgeS001G011082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P00.a.hi = N3.frac (1680977063547) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680977063547 : Int) * 1099511627776 = (1680977063547 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G011082P00AtanValue.hi = q11EdgeS001G011082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P00_exact : edge (q11EdgeS001G011082X - pinnedEdge 0) q11EdgeS001G011082Y = q11EdgeS001G011082P00 := by
  rw [q11EdgeS001G011082P00U_exact]
  exact q11EdgeS001G011082P00AtU_exact

end Li2Lean.P0.Q11Data
end
