/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082P03U : Rat := ((556674638066672836191 : Rat) / 312516591761257951250)
def q11EdgeS000G009082P03LogArgument : Rat := ((309913842933915204828475777301751919388481 : Rat) / 97666620126072761172102045841347376562500)
def q11EdgeS000G009082P03AtanArgument : Rat := ((185558212688890945397 : Rat) / 1738142918750000000)
theorem q11EdgeS000G009082P03U_exact : q11EdgeS000G009082X - pinnedEdge 3 = q11EdgeS000G009082P03U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (20 : Int) * 1250066367045031805000) * (312516591761257951250 : Int) = (556674638066672836191 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 3) = N3.frac (556674638066672836191) (312516591761257951250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P03U = N3.frac (556674638066672836191) (312516591761257951250) := rfl
  have hInt9 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556674638066672836191 : Int) * 312516591761257951250 = (556674638066672836191 : Int) * 312516591761257951250 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 3) = q11EdgeS000G009082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P03LogArgument_exact : q11EdgeS000G009082P03U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P03LogArgument := by
  have hBridge1 : q11EdgeS000G009082P03U = N3.frac (556674638066672836191) (312516591761257951250) := rfl
  have hInt2 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556674638066672836191 : Int) * (556674638066672836191 : Int) * (97666620126072761172102045841347376562500 : Int) = (309886652666661197906561714801751919388481 : Int) * 312516591761257951250 * 312516591761257951250 := rfl
  have hBridge6 : (q11EdgeS000G009082P03U * q11EdgeS000G009082P03U) = N3.frac (309886652666661197906561714801751919388481) (97666620126072761172102045841347376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03U ^ 2) = (q11EdgeS000G009082P03U * q11EdgeS000G009082P03U) := pow_two q11EdgeS000G009082P03U
  have hBridge8 : (q11EdgeS000G009082P03U ^ 2) = N3.frac (309886652666661197906561714801751919388481) (97666620126072761172102045841347376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309886652666661197906561714801751919388481 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 97666620126072761172102045841347376562500) * (97666620126072761172102045841347376562500 : Int) = (309913842933915204828475777301751919388481 : Int) * 97666620126072761172102045841347376562500 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P03U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (309913842933915204828475777301751919388481) (97666620126072761172102045841347376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P03LogArgument = N3.frac (309913842933915204828475777301751919388481) (97666620126072761172102045841347376562500) := rfl
  have hInt23 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309913842933915204828475777301751919388481 : Int) * 97666620126072761172102045841347376562500 = (309913842933915204828475777301751919388481 : Int) * 97666620126072761172102045841347376562500 := rfl
  have hBridge26 : ((q11EdgeS000G009082P03U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P03AtanArgument_exact : q11EdgeS000G009082P03U / q11EdgeS000G009082Y = q11EdgeS000G009082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P03U = N3.frac (556674638066672836191) (312516591761257951250) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1738142918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556674638066672836191 : Int) * 250013273409006361 * (1738142918750000000 : Int) = (185558212688890945397 : Int) * 312516591761257951250 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P03U / q11EdgeS000G009082Y) = N3.frac (185558212688890945397) (1738142918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P03AtanArgument = N3.frac (185558212688890945397) (1738142918750000000) := rfl
  have hInt10 : (1738142918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1738142918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185558212688890945397 : Int) * 1738142918750000000 = (185558212688890945397 : Int) * 1738142918750000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P03U / q11EdgeS000G009082Y) = q11EdgeS000G009082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P03LogK : Int := 2
def q11EdgeS000G009082P03LogDown : Rat := ((872237294263 : Rat) / 1099511627776)
def q11EdgeS000G009082P03LogUp : Rat := ((109029661783 : Rat) / 137438953472)
def q11EdgeS000G009082P03LogY : Rat := ((-227274333513 : Rat) / 1971748922039)
theorem q11EdgeS000G009082P03LogK_exact : logRed q11EdgeS000G009082P03LogArgument = q11EdgeS000G009082P03LogK := by
  have hBridge1 : q11EdgeS000G009082P03LogArgument = N3.frac (309913842933915204828475777301751919388481) (97666620126072761172102045841347376562500) := rfl
  have hInt2 : (97666620126072761172102045841347376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (39688641963122004694239417092726433989921 : Int) * 309913842933915204828475777301751919388481 + (-125939236309620233775134483576129852294552 : Int) * 97666620126072761172102045841347376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P03LogArgument.num = (309913842933915204828475777301751919388481 : Int) ∧ q11EdgeS000G009082P03LogArgument.den = (97666620126072761172102045841347376562500 : Nat) := N3.canonical hInt2 (39688641963122004694239417092726433989921) (-125939236309620233775134483576129852294552) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309913842933915204828475777301751919388481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309913842933915204828475777301751919388481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309913842933915204828475777301751919388481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97666620126072761172102045841347376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97666620126072761172102045841347376562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97666620126072761172102045841347376562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195333240252145522344204091682694753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309913842933915204828475777301751919388481 : Int) * 1 * (195333240252145522344204091682694753125000 : Int) = (309913842933915204828475777301751919388481 : Int) * 97666620126072761172102045841347376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P03LogArgument / pow2z (1 : Int)) = N3.frac (309913842933915204828475777301751919388481) (195333240252145522344204091682694753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195333240252145522344204091682694753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195333240252145522344204091682694753124999 rfl
  have hInt41 : (4 : Int) * 195333240252145522344204091682694753125000 < (309913842933915204828475777301751919388481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148408567793163525108610965174476745665442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309913842933915204828475777301751919388481 : Int) - (Nat.log2 97666620126072761172102045841347376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G009082P03LogDown_exact : rdn (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK) = q11EdgeS000G009082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogArgument = N3.frac (309913842933915204828475777301751919388481) (97666620126072761172102045841347376562500) := rfl
  have hInt10 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309913842933915204828475777301751919388481 : Int) * 1 * (390666480504291044688408183365389506250000 : Int) = (309913842933915204828475777301751919388481 : Int) * 97666620126072761172102045841347376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK) = N3.frac (309913842933915204828475777301751919388481) (390666480504291044688408183365389506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390666480504291044688408183365389506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872237294263 : Int) * 390666480504291044688408183365389506250000 ≤ (309913842933915204828475777301751919388481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272841877635084998901617610767551170298256 rfl
  have hInt18 : (309913842933915204828475777301751919388481 : Int) * 1099511627776 < ((872237294263 : Int)+1) * 390666480504291044688408183365389506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117824602869206045786790572597838335951743 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK)) = N3.frac (872237294263) 1099511627776 := root129_rdn_cert (872237294263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P03LogDown = N3.frac (872237294263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872237294263 : Int) * 1099511627776 = (872237294263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK)) = q11EdgeS000G009082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P03LogUp_exact : rup (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK) = q11EdgeS000G009082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogArgument = N3.frac (309913842933915204828475777301751919388481) (97666620126072761172102045841347376562500) := rfl
  have hInt10 : (97666620126072761172102045841347376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309913842933915204828475777301751919388481 : Int) * 1 * (390666480504291044688408183365389506250000 : Int) = (309913842933915204828475777301751919388481 : Int) * 97666620126072761172102045841347376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK) = N3.frac (309913842933915204828475777301751919388481) (390666480504291044688408183365389506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390666480504291044688408183365389506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872237294264 : Int)-1) * 390666480504291044688408183365389506250000 < (309913842933915204828475777301751919388481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272841877635084998901617610767551170298255 rfl
  have hInt18 : (309913842933915204828475777301751919388481 : Int) * 1099511627776 ≤ (872237294264 : Int) * 390666480504291044688408183365389506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117824602869206045786790572597838335951744 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK)) = N3.frac (872237294264) 1099511627776 := root129_rup_cert (872237294264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P03LogUp = N3.frac (109029661783) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872237294264 : Int) * 137438953472 = (109029661783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P03LogArgument / pow2z q11EdgeS000G009082P03LogK)) = q11EdgeS000G009082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P03LogY_exact : logCoordinate q11EdgeS000G009082P03LogDown = q11EdgeS000G009082P03LogY := by
  have hBridge1 : q11EdgeS000G009082P03LogDown = N3.frac (872237294263) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872237294263 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227274333513 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P03LogDown - (1 : Rat)) = N3.frac (-227274333513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872237294263 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971748922039 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P03LogDown + (1 : Rat)) = N3.frac (1971748922039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227274333513 : Int) * 1099511627776 * (1971748922039 : Int) = (-227274333513 : Int) * 1099511627776 * (1971748922039 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P03LogDown - (1 : Rat)) / (q11EdgeS000G009082P03LogDown + (1 : Rat))) = N3.frac (-227274333513) (1971748922039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P03LogDown = ((q11EdgeS000G009082P03LogDown - (1 : Rat)) / (q11EdgeS000G009082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P03LogDown = N3.frac (-227274333513) (1971748922039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt23 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227274333513 : Int) * 1971748922039 = (-227274333513 : Int) * 1971748922039 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P03LogDown = q11EdgeS000G009082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P03LogH0 : Rat := ((343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932 : Rat) / 341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385)
def q11EdgeS000G009082P03LogH1 : Rat := ((88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489 : Rat) / 263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555)
def q11EdgeS000G009082P03LogH2 : Rat := ((4568199858219473965534338388751281783982292498112507151091665513675071909472 : Rat) / 22624052604261903926239812557644254934911349262013222791308533340795450527985)
def q11EdgeS000G009082P03LogH3 : Rat := ((168001139595266031797250550758887853778117003309975 : Rat) / 1163850435533898518356116448139905158631812814478957)
def q11EdgeS000G009082P03LogH4 : Rat := ((43230614531245548693383252 : Rat) / 384891587344633891491834579)
def q11EdgeS000G009082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P03LogP1 : Rat := ((51653622673778354921169 : Rat) / 3887793811561958499917521)
def q11EdgeS000G009082P03LogP2 : Rat := ((2668096735325069367737078208512782000204326561 : Rat) / 15114940721219461277352161664154612449763802785441)
def q11EdgeS000G009082P03LogP3 : Rat := ((137816862023621009342736928279324508116965847262463638295279887869809 : Rat) / 58763772998082867340882630019855207623146361719514864393009177508559611761)
def q11EdgeS000G009082P03LogP4 : Rat := ((7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721 : Rat) / 228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481)
def q11EdgeS000G009082P03LogP5 : Rat := ((367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849 : Rat) / 888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601)
def q11EdgeS000G009082P03LogP6 : Rat := ((18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481 : Rat) / 3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121)
theorem q11EdgeS000G009082P03LogH6_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 6 0 = q11EdgeS000G009082P03LogH6 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P03LogH5_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 5 1 = q11EdgeS000G009082P03LogH5 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51653622673778354921169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887793811561958499917521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH6)) = q11EdgeS000G009082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 5 0 q11EdgeS000G009082P03LogH6 q11EdgeS000G009082P03LogH5 q11EdgeS000G009082P03LogH6_exact hBridge32
theorem q11EdgeS000G009082P03LogH4_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 4 2 = q11EdgeS000G009082P03LogH4 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH4 = N3.frac (43230614531245548693383252) (384891587344633891491834579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42765731927181543499092731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51653622673778354921169 : Int) * (1 : Int) * (42765731927181543499092731 : Int) = (51653622673778354921169 : Int) * 3887793811561958499917521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH5) = N3.frac (51653622673778354921169) (42765731927181543499092731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42765731927181543499092731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384891587344633891491834579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42765731927181543499092731 + (51653622673778354921169 : Int) * 9) * (384891587344633891491834579 : Int) = (43230614531245548693383252 : Int) * 9 * 42765731927181543499092731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH5)) = N3.frac (43230614531245548693383252) (384891587344633891491834579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384891587344633891491834579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384891587344633891491834579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43230614531245548693383252 : Int) * 384891587344633891491834579 = (43230614531245548693383252 : Int) * 384891587344633891491834579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH5)) = q11EdgeS000G009082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 4 1 q11EdgeS000G009082P03LogH5 q11EdgeS000G009082P03LogH4 q11EdgeS000G009082P03LogH5_exact hBridge32
theorem q11EdgeS000G009082P03LogH3_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 3 3 = q11EdgeS000G009082P03LogH3 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH3 = N3.frac (168001139595266031797250550758887853778117003309975) (1163850435533898518356116448139905158631812814478957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P03LogH4 = N3.frac (43230614531245548693383252) (384891587344633891491834579) := rfl
  have hInt19 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384891587344633891491834579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166264347933414074050873778305700736947401830639851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51653622673778354921169 : Int) * (43230614531245548693383252 : Int) * (166264347933414074050873778305700736947401830639851 : Int) = (248113094550279678053824636169588118673596095732 : Int) * 3887793811561958499917521 * 384891587344633891491834579 := rfl
  have hBridge23 : ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH4) = N3.frac (248113094550279678053824636169588118673596095732) (166264347933414074050873778305700736947401830639851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166264347933414074050873778305700736947401830639851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163850435533898518356116448139905158631812814478957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166264347933414074050873778305700736947401830639851 + (248113094550279678053824636169588118673596095732 : Int) * 7) * (1163850435533898518356116448139905158631812814478957 : Int) = (168001139595266031797250550758887853778117003309975 : Int) * 7 * 166264347933414074050873778305700736947401830639851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH4)) = N3.frac (168001139595266031797250550758887853778117003309975) (1163850435533898518356116448139905158631812814478957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163850435533898518356116448139905158631812814478957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163850435533898518356116448139905158631812814478957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168001139595266031797250550758887853778117003309975 : Int) * 1163850435533898518356116448139905158631812814478957 = (168001139595266031797250550758887853778117003309975 : Int) * 1163850435533898518356116448139905158631812814478957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH4)) = q11EdgeS000G009082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 3 2 q11EdgeS000G009082P03LogH4 q11EdgeS000G009082P03LogH3 q11EdgeS000G009082P03LogH4_exact hBridge32
theorem q11EdgeS000G009082P03LogH2_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 2 4 = q11EdgeS000G009082P03LogH2 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH2 = N3.frac (4568199858219473965534338388751281783982292498112507151091665513675071909472) (22624052604261903926239812557644254934911349262013222791308533340795450527985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P03LogH3 = N3.frac (168001139595266031797250550758887853778117003309975) (1163850435533898518356116448139905158631812814478957) := rfl
  have hInt19 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163850435533898518356116448139905158631812814478957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4524810520852380785247962511528850986982269852402644558261706668159090105597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51653622673778354921169 : Int) * (168001139595266031797250550758887853778117003309975 : Int) * (4524810520852380785247962511528850986982269852402644558261706668159090105597 : Int) = (8677867473418636057275175444486159400004529141972518565991769103196360775 : Int) * 3887793811561958499917521 * 1163850435533898518356116448139905158631812814478957 := rfl
  have hBridge23 : ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH3) = N3.frac (8677867473418636057275175444486159400004529141972518565991769103196360775) (4524810520852380785247962511528850986982269852402644558261706668159090105597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4524810520852380785247962511528850986982269852402644558261706668159090105597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22624052604261903926239812557644254934911349262013222791308533340795450527985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4524810520852380785247962511528850986982269852402644558261706668159090105597 + (8677867473418636057275175444486159400004529141972518565991769103196360775 : Int) * 5) * (22624052604261903926239812557644254934911349262013222791308533340795450527985 : Int) = (4568199858219473965534338388751281783982292498112507151091665513675071909472 : Int) * 5 * 4524810520852380785247962511528850986982269852402644558261706668159090105597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH3)) = N3.frac (4568199858219473965534338388751281783982292498112507151091665513675071909472) (22624052604261903926239812557644254934911349262013222791308533340795450527985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22624052604261903926239812557644254934911349262013222791308533340795450527985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22624052604261903926239812557644254934911349262013222791308533340795450527985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4568199858219473965534338388751281783982292498112507151091665513675071909472 : Int) * 22624052604261903926239812557644254934911349262013222791308533340795450527985 = (4568199858219473965534338388751281783982292498112507151091665513675071909472 : Int) * 22624052604261903926239812557644254934911349262013222791308533340795450527985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH3)) = q11EdgeS000G009082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 2 3 q11EdgeS000G009082P03LogH3 q11EdgeS000G009082P03LogH2 q11EdgeS000G009082P03LogH3_exact hBridge32
theorem q11EdgeS000G009082P03LogH1_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 1 5 = q11EdgeS000G009082P03LogH1 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH1 = N3.frac (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489) (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P03LogH2 = N3.frac (4568199858219473965534338388751281783982292498112507151091665513675071909472) (22624052604261903926239812557644254934911349262013222791308533340795450527985) := rfl
  have hInt19 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22624052604261903926239812557644254934911349262013222791308533340795450527985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87957651707301640971057847666196333206897147031412863929693964998019674210445828964950190658402325185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51653622673778354921169 : Int) * (4568199858219473965534338388751281783982292498112507151091665513675071909472 : Int) * (87957651707301640971057847666196333206897147031412863929693964998019674210445828964950190658402325185 : Int) = (235964071774876486676786377592401624694458706420341252048763351063379788021197779146233484864412768 : Int) * 3887793811561958499917521 * 22624052604261903926239812557644254934911349262013222791308533340795450527985 := rfl
  have hBridge23 : ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH2) = N3.frac (235964071774876486676786377592401624694458706420341252048763351063379788021197779146233484864412768) (87957651707301640971057847666196333206897147031412863929693964998019674210445828964950190658402325185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87957651707301640971057847666196333206897147031412863929693964998019674210445828964950190658402325185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87957651707301640971057847666196333206897147031412863929693964998019674210445828964950190658402325185 + (235964071774876486676786377592401624694458706420341252048763351063379788021197779146233484864412768 : Int) * 3) * (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 : Int) = (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489 : Int) * 3 * 87957651707301640971057847666196333206897147031412863929693964998019674210445828964950190658402325185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH2)) = N3.frac (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489) (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489 : Int) * 263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 = (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489 : Int) * 263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH2)) = q11EdgeS000G009082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 1 4 q11EdgeS000G009082P03LogH2 q11EdgeS000G009082P03LogH1 q11EdgeS000G009082P03LogH2_exact hBridge32
theorem q11EdgeS000G009082P03LogH0_exact : hsum (q11EdgeS000G009082P03LogY ^ 2) 0 6 = q11EdgeS000G009082P03LogH0 := by
  have hBridge1 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt2 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge6 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge8 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P03LogH0 = N3.frac (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932) (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P03LogH1 = N3.frac (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489) (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555) := rfl
  have hInt19 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51653622673778354921169 : Int) * (88665543922626270431088206798973538080980523150673887685840255051209813574509422302388891112995563489 : Int) * (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) = (1526632183314886314164996520177070145532221692916729578277846950909404318030098113064557718520526493002152790862642443199547 : Int) * 3887793811561958499917521 * 263872955121904922913173542998588999620691441094238591789081894994059022631337486894850571975206975555 := rfl
  have hBridge23 : ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH1) = N3.frac (1526632183314886314164996520177070145532221692916729578277846950909404318030098113064557718520526493002152790862642443199547) (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 + (1526632183314886314164996520177070145532221692916729578277846950909404318030098113064557718520526493002152790862642443199547 : Int) * 1) * (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) = (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932 : Int) * 1 * 341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH1)) = N3.frac (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932) (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932 : Int) * 341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 = (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932 : Int) * 341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P03LogY ^ 2) * q11EdgeS000G009082P03LogH1)) = q11EdgeS000G009082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 0 5 q11EdgeS000G009082P03LogH1 q11EdgeS000G009082P03LogH0 q11EdgeS000G009082P03LogH1_exact hBridge32
theorem q11EdgeS000G009082P03LogP0_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P03LogP0 := by
  have hBridge1 : q11EdgeS000G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P03LogP1_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P03LogP1 := by
  have hBridge1 : q11EdgeS000G009082P03LogP1 = N3.frac (51653622673778354921169) (3887793811561958499917521) := rfl
  have hBridge2 : q11EdgeS000G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt4 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge8 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge10 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51653622673778354921169 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1 * 3887793811561958499917521 := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogP0 * (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51653622673778354921169 : Int) * 3887793811561958499917521 = (51653622673778354921169 : Int) * 3887793811561958499917521 := rfl
  have hBridge19 : (q11EdgeS000G009082P03LogP0 * (q11EdgeS000G009082P03LogY ^ 2)) = q11EdgeS000G009082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 0 q11EdgeS000G009082P03LogP0 q11EdgeS000G009082P03LogP1 q11EdgeS000G009082P03LogP0_exact hBridge19
theorem q11EdgeS000G009082P03LogP2_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P03LogP2 := by
  have hBridge1 : q11EdgeS000G009082P03LogP2 = N3.frac (2668096735325069367737078208512782000204326561) (15114940721219461277352161664154612449763802785441) := rfl
  have hBridge2 : q11EdgeS000G009082P03LogP1 = N3.frac (51653622673778354921169) (3887793811561958499917521) := rfl
  have hBridge3 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt4 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge8 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge10 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge9.trans hBridge8
  have hInt11 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15114940721219461277352161664154612449763802785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51653622673778354921169 : Int) * (51653622673778354921169 : Int) * (15114940721219461277352161664154612449763802785441 : Int) = (2668096735325069367737078208512782000204326561 : Int) * 3887793811561958499917521 * 3887793811561958499917521 := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogP1 * (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (2668096735325069367737078208512782000204326561) (15114940721219461277352161664154612449763802785441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15114940721219461277352161664154612449763802785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15114940721219461277352161664154612449763802785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2668096735325069367737078208512782000204326561 : Int) * 15114940721219461277352161664154612449763802785441 = (2668096735325069367737078208512782000204326561 : Int) * 15114940721219461277352161664154612449763802785441 := rfl
  have hBridge19 : (q11EdgeS000G009082P03LogP1 * (q11EdgeS000G009082P03LogY ^ 2)) = q11EdgeS000G009082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 1 q11EdgeS000G009082P03LogP1 q11EdgeS000G009082P03LogP2 q11EdgeS000G009082P03LogP1_exact hBridge19
theorem q11EdgeS000G009082P03LogP3_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P03LogP3 := by
  have hBridge1 : q11EdgeS000G009082P03LogP3 = N3.frac (137816862023621009342736928279324508116965847262463638295279887869809) (58763772998082867340882630019855207623146361719514864393009177508559611761) := rfl
  have hBridge2 : q11EdgeS000G009082P03LogP2 = N3.frac (2668096735325069367737078208512782000204326561) (15114940721219461277352161664154612449763802785441) := rfl
  have hBridge3 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt4 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge8 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge10 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge9.trans hBridge8
  have hInt11 : (15114940721219461277352161664154612449763802785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58763772998082867340882630019855207623146361719514864393009177508559611761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2668096735325069367737078208512782000204326561 : Int) * (51653622673778354921169 : Int) * (58763772998082867340882630019855207623146361719514864393009177508559611761 : Int) = (137816862023621009342736928279324508116965847262463638295279887869809 : Int) * 15114940721219461277352161664154612449763802785441 * 3887793811561958499917521 := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogP2 * (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (137816862023621009342736928279324508116965847262463638295279887869809) (58763772998082867340882630019855207623146361719514864393009177508559611761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58763772998082867340882630019855207623146361719514864393009177508559611761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58763772998082867340882630019855207623146361719514864393009177508559611761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137816862023621009342736928279324508116965847262463638295279887869809 : Int) * 58763772998082867340882630019855207623146361719514864393009177508559611761 = (137816862023621009342736928279324508116965847262463638295279887869809 : Int) * 58763772998082867340882630019855207623146361719514864393009177508559611761 := rfl
  have hBridge19 : (q11EdgeS000G009082P03LogP2 * (q11EdgeS000G009082P03LogY ^ 2)) = q11EdgeS000G009082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 2 q11EdgeS000G009082P03LogP2 q11EdgeS000G009082P03LogP3 q11EdgeS000G009082P03LogP2_exact hBridge19
theorem q11EdgeS000G009082P03LogP4_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P03LogP4 := by
  have hBridge1 : q11EdgeS000G009082P03LogP4 = N3.frac (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721) (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481) := rfl
  have hBridge2 : q11EdgeS000G009082P03LogP3 = N3.frac (137816862023621009342736928279324508116965847262463638295279887869809) (58763772998082867340882630019855207623146361719514864393009177508559611761) := rfl
  have hBridge3 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt4 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge8 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge10 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge9.trans hBridge8
  have hInt11 : (58763772998082867340882630019855207623146361719514864393009177508559611761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137816862023621009342736928279324508116965847262463638295279887869809 : Int) * (51653622673778354921169 : Int) * (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 : Int) = (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721 : Int) * 58763772998082867340882630019855207623146361719514864393009177508559611761 * 3887793811561958499917521 := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogP3 * (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721) (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721 : Int) * 228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 = (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721 : Int) * 228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 := rfl
  have hBridge19 : (q11EdgeS000G009082P03LogP3 * (q11EdgeS000G009082P03LogY ^ 2)) = q11EdgeS000G009082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 3 q11EdgeS000G009082P03LogP3 q11EdgeS000G009082P03LogP4 q11EdgeS000G009082P03LogP3_exact hBridge19
theorem q11EdgeS000G009082P03LogP5_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P03LogP5 := by
  have hBridge1 : q11EdgeS000G009082P03LogP5 = N3.frac (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849) (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601) := rfl
  have hBridge2 : q11EdgeS000G009082P03LogP4 = N3.frac (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721) (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481) := rfl
  have hBridge3 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt4 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge8 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge10 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge9.trans hBridge8
  have hInt11 : (228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7118740189052293262521295506986189503908638458450997421564580464590915341247153343530086721 : Int) * (51653622673778354921169 : Int) * (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 : Int) = (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849 : Int) * 228461433005978288236513890042068397939992589691981464752451857137713439507651503805065430281564481 * 3887793811561958499917521 := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogP4 * (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849) (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849 : Int) * 888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 = (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849 : Int) * 888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 := rfl
  have hBridge19 : (q11EdgeS000G009082P03LogP4 * (q11EdgeS000G009082P03LogY ^ 2)) = q11EdgeS000G009082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 4 q11EdgeS000G009082P03LogP4 q11EdgeS000G009082P03LogP5 q11EdgeS000G009082P03LogP4_exact hBridge19
theorem q11EdgeS000G009082P03LogP6_exact : (q11EdgeS000G009082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P03LogP6 := by
  have hBridge1 : q11EdgeS000G009082P03LogP6 = N3.frac (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481) (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121) := rfl
  have hBridge2 : q11EdgeS000G009082P03LogP5 = N3.frac (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849) (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601) := rfl
  have hBridge3 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hInt4 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge8 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge10 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge9.trans hBridge8
  have hInt11 : (888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367708719637968748106287520624163300843493859018090712378698500399437499628626711348343426084350840658903688696849 : Int) * (51653622673778354921169 : Int) * (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 : Int) = (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481 : Int) * 888210945421219359187339585278146954791534604257329501312025694410344262537376664808875441122605649849771652771845343171601 * 3887793811561958499917521 := rfl
  have hBridge15 : (q11EdgeS000G009082P03LogP5 * (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481) (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481 : Int) * 3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 = (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481 : Int) * 3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 := rfl
  have hBridge19 : (q11EdgeS000G009082P03LogP5 * (q11EdgeS000G009082P03LogY ^ 2)) = q11EdgeS000G009082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03LogY ^ 2) 5 q11EdgeS000G009082P03LogP5 q11EdgeS000G009082P03LogP6 q11EdgeS000G009082P03LogP5_exact hBridge19
def q11EdgeS000G009082P03LogPositive : QI := ⟨((634821998827 : Rat) / 549755813888), ((317410999415 : Rat) / 274877906944)⟩
theorem q11EdgeS000G009082P03LogPositive_exact : logPos q11EdgeS000G009082P03LogArgument q11EdgeS000G009082P03LogK = q11EdgeS000G009082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P03LogArgument q11EdgeS000G009082P03LogK q11EdgeS000G009082P03LogDown q11EdgeS000G009082P03LogUp q11EdgeS000G009082P03LogY q11EdgeS000G009082P03LogH0 q11EdgeS000G009082P03LogP6 q11EdgeS000G009082P03LogPositive
    q11EdgeS000G009082P03LogDown_exact q11EdgeS000G009082P03LogUp_exact q11EdgeS000G009082P03LogY_exact q11EdgeS000G009082P03LogH0_exact q11EdgeS000G009082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03LogDown = N3.frac (872237294263) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P03LogUp = N3.frac (109029661783) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G009082P03LogY = N3.frac (-227274333513) (1971748922039) := rfl
  have hBridge7 : q11EdgeS000G009082P03LogH0 = N3.frac (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932) (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385) := rfl
  have hBridge8 : q11EdgeS000G009082P03LogP6 = N3.frac (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481) (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872237294263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872237294262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971748922039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971748922038 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227274333513 : Int) * 1 < (0 : Int) * 1971748922039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227274333512 rfl
  have hBridge16 : q11EdgeS000G009082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082P03LogY) = N3.frac (227274333513) (1971748922039) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227274333513) (1971748922039))
  have hInt18 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227274333513 : Int) * (343487846170484339601290736852263647740273044331988587583407739298891945394920114064481602550723701685164239108023099564265932 : Int) * (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) = (-78065971308212697655287304372638888085528764679192208548941221246481724789034458499882993725565890076307937403217719564476980406391779116 : Int) * 1971748922039 * 341961213987169453287125740332086577594740822639071858005129892347982541076890015951417044832203175192162086317160457121066385 := rfl
  have hBridge22 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0) = N3.frac (-78065971308212697655287304372638888085528764679192208548941221246481724789034458499882993725565890076307937403217719564476980406391779116) (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78065971308212697655287304372638888085528764679192208548941221246481724789034458499882993725565890076307937403217719564476980406391779116 : Int) * (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) = (-156131942616425395310574608745277776171057529358384417097882442492963449578068916999765987451131780152615874806435439128953960812783558232 : Int) * 1 * 674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) = N3.frac (-156131942616425395310574608745277776171057529358384417097882442492963449578068916999765987451131780152615874806435439128953960812783558232) (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6808805947816555452048428126727932507876954158670227796899997836498723080326895583077162870589793358653264822119380665415440321587252451469796395526410912885719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227274333513 : Int) * (18993487458037790770335323976320791629252683508417736431937624218641897311016884467191600605268391758653982110720493190690976219733696481 : Int) * (6808805947816555452048428126727932507876954158670227796899997836498723080326895583077162870589793358653264822119380665415440321587252451469796395526410912885719 : Int) = (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * 1971748922039 * 3453181016970213103221156377892168265194141993464042202810901392540027429525753032629607037927539277322901860982372832171949213893140108499049521121 := rfl
  have hBridge32 : ((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) = N3.frac (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753) (6808805947816555452048428126727932507876954158670227796899997836498723080326895583077162870589793358653264822119380665415440321587252451469796395526410912885719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971748922039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227274333513 : Int) * (-227274333513 : Int) * (3887793811561958499917521 : Int) = (51653622673778354921169 : Int) * 1971748922039 * 1971748922039 := rfl
  have hBridge37 : (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) = N3.frac (51653622673778354921169) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082P03LogY ^ 2) = (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogY) := pow_two q11EdgeS000G009082P03LogY
  have hBridge39 : (q11EdgeS000G009082P03LogY ^ 2) = N3.frac (51653622673778354921169) (3887793811561958499917521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887793811561958499917521 - (51653622673778354921169 : Int) * 1) * (3887793811561958499917521 : Int) = (3836140188888180144996352 : Int) * 1 * 3887793811561958499917521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2)) = N3.frac (3836140188888180144996352) (3887793811561958499917521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6808805947816555452048428126727932507876954158670227796899997836498723080326895583077162870589793358653264822119380665415440321587252451469796395526410912885719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887793811561958499917521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6718343461806733984121159690956785767678774013826672349343756355196883989281293405079652947686820823276983334868108402322614418831963011480180535717526427926528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836140188888180144996352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * 3887793811561958499917521 * (6718343461806733984121159690956785767678774013826672349343756355196883989281293405079652947686820823276983334868108402322614418831963011480180535717526427926528 : Int) = (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * 6808805947816555452048428126727932507876954158670227796899997836498723080326895583077162870589793358653264822119380665415440321587252451469796395526410912885719 * (3836140188888180144996352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))) = N3.frac (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753) (6718343461806733984121159690956785767678774013826672349343756355196883989281293405079652947686820823276983334868108402322614418831963011480180535717526427926528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6718343461806733984121159690956785767678774013826672349343756355196883989281293405079652947686820823276983334868108402322614418831963011480180535717526427926528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * (3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 : Int) = (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * 1 * 6718343461806733984121159690956785767678774013826672349343756355196883989281293405079652947686820823276983334868108402322614418831963011480180535717526427926528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2)))) = N3.frac (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753) (3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G009082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G009082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((109029661783 : Int) * 1099511627776 - (872237294263 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G009082P03LogUp - q11EdgeS000G009082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872237294263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872237294263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872237294263 : Int) = (1 : Int) * 1099511627776 * (872237294263 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082P03LogUp - q11EdgeS000G009082P03LogDown) / q11EdgeS000G009082P03LogDown) = N3.frac (1) (872237294263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-156131942616425395310574608745277776171057529358384417097882442492963449578068916999765987451131780152615874806435439128953960812783558232 : Int) * 3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 - (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * 674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015) * (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) = (-299472009921688251541348937250106582179006435192834319461647700527258496436281576027617872433272032969152008166162119383112476660473443383215784706370171369869737 : Int) * 674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 * 3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) = N3.frac (-299472009921688251541348937250106582179006435192834319461647700527258496436281576027617872433272032969152008166162119383112476660473443383215784706370171369869737) (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-299472009921688251541348937250106582179006435192834319461647700527258496436281576027617872433272032969152008166162119383112476660473443383215784706370171369869737 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640) * (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 : Int) = (142421370418874135415806578161523220007956081843579461835255169001167258001550941183234571352805100059125618894263278670147748384709787463854420298947383781571904962701823350951 : Int) * 1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogK : Rat) * L2.lo)) = N3.frac (142421370418874135415806578161523220007956081843579461835255169001167258001550941183234571352805100059125618894263278670147748384709787463854420298947383781571904962701823350951) (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-156131942616425395310574608745277776171057529358384417097882442492963449578068916999765987451131780152615874806435439128953960812783558232 : Int) * 3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 + (4316732203113063452094903608239236911422953038642367572756722231480484601379149289570693142434061133433465734197425062144946436283308106067108467753 : Int) * 674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015) * (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) = (-299472009918364367744951878391993506400662222771038645621893077496235820318041602884555927480302599249477781093418350767780459362621834627277637464698497849699927 : Int) * 674261655058349178695719143656441535256050946434178023185075738169310690044749927166768073142427546318578660377626402795859125941908559015 * 3359171730903366992060579845478392883839387006913336174671878177598441994640646702539826473843410411638491667434054201161307209415981505740090267858763213963264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) = N3.frac (-299472009918364367744951878391993506400662222771038645621893077496235820318041602884555927480302599249477781093418350767780459362621834627277637464698497849699927) (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872237294263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-299472009918364367744951878391993506400662222771038645621893077496235820318041602884555927480302599249477781093418350767780459362621834627277637464698497849699927 : Int) * 872237294263 + (1 : Int) * 1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640) * (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) = (-299472009916881650685151587732539260688172985137164331483758220574010243332072835742357965898898618033649986015536586649495456400643293617284092526821039431298647 : Int) * 1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 * 872237294263 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogUp - q11EdgeS000G009082P03LogDown) / q11EdgeS000G009082P03LogDown)) = N3.frac (-299472009916881650685151587732539260688172985137164331483758220574010243332072835742357965898898618033649986015536586649495456400643293617284092526821039431298647) (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-299472009916881650685151587732539260688172985137164331483758220574010243332072835742357965898898618033649986015536586649495456400643293617284092526821039431298647 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640) * (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 : Int) = (142421370419332528594630422284444487906012121323472988913735489736008749887566459989883846834052688493007158099383838243376456541653525590687944881886478105492246407313491715929 : Int) * 1293281116397796291943323240509181260278163997661634427248673098375400167936648980477833192429713008480819291962110867447103275625152879709934753125623837375856640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogUp - q11EdgeS000G009082P03LogDown) / q11EdgeS000G009082P03LogDown)) + ((q11EdgeS000G009082P03LogK : Rat) * L2.hi)) = N3.frac (142421370419332528594630422284444487906012121323472988913735489736008749887566459989883846834052688493007158099383838243376456541653525590687944881886478105492246407313491715929) (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269643997654 : Int) * 123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 ≤ (142421370418874135415806578161523220007956081843579461835255169001167258001550941183234571352805100059125618894263278670147748384709787463854420298947383781571904962701823350951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119055294871472092984551736561414773181939951558777809330934662174644480706577109382385972206249643295875665550429109617146995386341722832726987945998620473454359527340927614976 rfl
  have hInt115 : (142421370418874135415806578161523220007956081843579461835255169001167258001550941183234571352805100059125618894263278670147748384709787463854420298947383781571904962701823350951 : Int) * 1099511627776 < ((1269643997654 : Int)+1) * 123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4281603588705928631747248014732426475325139160601084258912244332408910553250407218969884920912623290506179157261212061692046860014562234825078201388296390545640472659072385023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogK : Rat) * L2.lo))) = N3.frac (1269643997654) 1099511627776 := root129_rdn_cert (1269643997654 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269643997660 : Int)-1) * 123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 < (142421370419332528594630422284444487906012121323472988913735489736008749887566459989883846834052688493007158099383838243376456541653525590687944881886478105492246407313491715929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6379432780601889657911112562048769501066879187714492929833350576596858303525423093188408782040031742434052696654278797810169239562056249641775569920871676145187707386178043903 rfl
  have hInt119 : (142421370419332528594630422284444487906012121323472988913735489736008749887566459989883846834052688493007158099383838243376456541653525590687944881886478105492246407313491715929 : Int) * 1099511627776 ≤ (1269643997660 : Int) * 123336898460178021616298984576147199657265090719378893589846906507053391259827516601355857127162266586381844707690321678839042246356285067552066147386916864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116957465679576131958387872014098430156198211531664400660013555930456532956302093508167448345122234843947792011036042881028873006794228817910290577466045187854812292613821956096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogUp - q11EdgeS000G009082P03LogDown) / q11EdgeS000G009082P03LogDown)) + ((q11EdgeS000G009082P03LogK : Rat) * L2.hi))) = N3.frac (1269643997660) 1099511627776 := root129_rup_cert (1269643997660 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082P03LogPositive.lo = N3.frac (634821998827) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G009082P03LogPositive.hi = N3.frac (317410999415) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269643997654 : Int) * 549755813888 = (634821998827 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogK : Rat) * L2.lo))) = q11EdgeS000G009082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269643997660 : Int) * 274877906944 = (317410999415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082P03LogY * q11EdgeS000G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P03LogY) * q11EdgeS000G009082P03LogP6) / ((1 : Rat) - (q11EdgeS000G009082P03LogY ^ 2))))) + ((q11EdgeS000G009082P03LogUp - q11EdgeS000G009082P03LogDown) / q11EdgeS000G009082P03LogDown)) + ((q11EdgeS000G009082P03LogK : Rat) * L2.hi))) = q11EdgeS000G009082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082P03LogValue : QI := ⟨((634821998827 : Rat) / 549755813888), ((317410999415 : Rat) / 274877906944)⟩
theorem q11EdgeS000G009082P03LogValue_exact : logI q11EdgeS000G009082P03LogArgument = q11EdgeS000G009082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P03LogArgument q11EdgeS000G009082P03LogK q11EdgeS000G009082P03LogPositive q11EdgeS000G009082P03LogValue q11EdgeS000G009082P03LogK_exact q11EdgeS000G009082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03LogArgument = N3.frac (309913842933915204828475777301751919388481) (97666620126072761172102045841347376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97666620126072761172102045841347376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97666620126072761172102045841347376562499 rfl
  have hInt7 : (0 : Int) * 97666620126072761172102045841347376562500 < (309913842933915204828475777301751919388481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309913842933915204828475777301751919388480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P03LogPositive.lo = N3.frac (634821998827) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G009082P03LogPositive.hi = N3.frac (317410999415) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G009082P03LogValue.lo = N3.frac (634821998827) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G009082P03LogValue.hi = N3.frac (317410999415) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634821998827 : Int) * 549755813888 = (634821998827 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G009082P03LogPositive.lo = q11EdgeS000G009082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317410999415 : Int) * 274877906944 = (317410999415 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G009082P03LogPositive.hi = q11EdgeS000G009082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P03AtanMagnitude : Rat := ((185558212688890945397 : Rat) / 1738142918750000000)
def q11EdgeS000G009082P03AtanReduced : Rat := ((1738142918750000000 : Rat) / 185558212688890945397)
def q11EdgeS000G009082P03AtanRatio : Rat := ((1738142918750000000 : Rat) / 185558212688890945397)
def q11EdgeS000G009082P03AtanDown : Rat := ((643702427 : Rat) / 68719476736)
def q11EdgeS000G009082P03AtanUp : Rat := ((10299238833 : Rat) / 1099511627776)
def q11EdgeS000G009082P03AtanIndex : Nat := 0
theorem q11EdgeS000G009082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P03AtanArgument = q11EdgeS000G009082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P03AtanArgument = N3.frac (185558212688890945397) (1738142918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1738142918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738142918749999999 rfl
  have hInt5 : (0 : Int) * 1738142918750000000 ≤ (185558212688890945397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185558212688890945397 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P03AtanMagnitude = N3.frac (185558212688890945397) (1738142918750000000) := rfl
  have hInt8 : (1738142918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1738142918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185558212688890945397 : Int) * 1738142918750000000 = (185558212688890945397 : Int) * 1738142918750000000 := rfl
  have hBridge11 : q11EdgeS000G009082P03AtanArgument = q11EdgeS000G009082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P03AtanMagnitude = q11EdgeS000G009082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P03AtanMagnitude = N3.frac (185558212688890945397) (1738142918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1738142918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738142918749999999 rfl
  have hInt5 : (1 : Int) * 1738142918750000000 < (185558212688890945397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183820069770140945396 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1738142918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1738142918750000000 * (185558212688890945397 : Int) = (1738142918750000000 : Int) * 1 * (185558212688890945397 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P03AtanMagnitude) = N3.frac (1738142918750000000) (185558212688890945397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P03AtanReduced = N3.frac (1738142918750000000) (185558212688890945397) := rfl
  have hInt14 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1738142918750000000 : Int) * 185558212688890945397 = (1738142918750000000 : Int) * 185558212688890945397 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P03AtanMagnitude) = q11EdgeS000G009082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P03AtanIndex_exact : atIdx q11EdgeS000G009082P03AtanReduced = q11EdgeS000G009082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P03AtanReduced = N3.frac (1738142918750000000) (185558212688890945397) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (185558212688890945397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185558212688890945396 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1738142918750000000 : Int) * 8 < (1 : Int) * 185558212688890945397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171653069338890945396 rfl
  have hBridge13 : q11EdgeS000G009082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P03AtanIndex]
theorem q11EdgeS000G009082P03AtanRatio_exact : (q11EdgeS000G009082P03AtanReduced - (q11EdgeS000G009082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P03AtanReduced * ((q11EdgeS000G009082P03AtanIndex : Rat) / 4)) = q11EdgeS000G009082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P03AtanReduced = N3.frac (1738142918750000000) (185558212688890945397) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1738142918750000000 : Int) * 1 - (0 : Int) * 185558212688890945397) * (185558212688890945397 : Int) = (1738142918750000000 : Int) * 185558212688890945397 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P03AtanReduced - ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1738142918750000000) (185558212688890945397) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1738142918750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 185558212688890945397 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P03AtanReduced * ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P03AtanReduced * ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1738142918750000000 : Int) * 1 * (185558212688890945397 : Int) = (1738142918750000000 : Int) * 185558212688890945397 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P03AtanReduced - ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P03AtanReduced * ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1738142918750000000) (185558212688890945397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P03AtanRatio = N3.frac (1738142918750000000) (185558212688890945397) := rfl
  have hInt35 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (185558212688890945397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1738142918750000000 : Int) * 185558212688890945397 = (1738142918750000000 : Int) * 185558212688890945397 := rfl
  have hBridge38 : ((q11EdgeS000G009082P03AtanReduced - ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P03AtanReduced * ((q11EdgeS000G009082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P03AtanDown_exact : rdn q11EdgeS000G009082P03AtanRatio = q11EdgeS000G009082P03AtanDown := by
  have hBridge1 : q11EdgeS000G009082P03AtanRatio = N3.frac (1738142918750000000) (185558212688890945397) := rfl
  have hInt2 : 0 < (185558212688890945397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10299238832 : Int) * 185558212688890945397 ≤ (1738142918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180199451354025943696 rfl
  have hInt4 : (1738142918750000000 : Int) * 1099511627776 < ((10299238832 : Int)+1) * 185558212688890945397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5358761334865001700 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P03AtanRatio) = N3.frac (10299238832) 1099511627776 := root129_rdn_cert (10299238832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10299238832 : Int) * 68719476736 = (643702427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P03AtanRatio) = q11EdgeS000G009082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P03AtanUp_exact : rup q11EdgeS000G009082P03AtanRatio = q11EdgeS000G009082P03AtanUp := by
  have hBridge1 : q11EdgeS000G009082P03AtanRatio = N3.frac (1738142918750000000) (185558212688890945397) := rfl
  have hInt2 : 0 < (185558212688890945397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10299238833 : Int)-1) * 185558212688890945397 < (1738142918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180199451354025943695 rfl
  have hInt4 : (1738142918750000000 : Int) * 1099511627776 ≤ (10299238833 : Int) * 185558212688890945397 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5358761334865001701 rfl
  have hBridge5 : (rup q11EdgeS000G009082P03AtanRatio) = N3.frac (10299238833) 1099511627776 := root129_rup_cert (10299238833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P03AtanUp = N3.frac (10299238833) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10299238833 : Int) * 1099511627776 = (10299238833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P03AtanRatio) = q11EdgeS000G009082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P03AtanH0 : Rat := ((8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G009082P03AtanH1 : Rat := ((574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G009082P03AtanH2 : Rat := ((72976844452049222153431453032570511764171754944428880218519527042093 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G009082P03AtanH3 : Rat := ((2207623117580950040703464684541997156685099599 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G009082P03AtanH4 : Rat := ((51942302136235366137695 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G009082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P03AtanP1 : Rat := ((414352814525690329 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G009082P03AtanP2 : Rat := ((171688254905361130503821934004128241 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G009082P03AtanP3 : Rat := ((71139511641040543317115012667898912519266636369481289 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G009082P03AtanP4 : Rat := ((29476856872448260291013432979302504210124907057004812729293230373754081 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G009082P03AtanP5 : Rat := ((12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G009082P03AtanP6 : Rat := ((5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G009082P03AtanH6_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 6 0 = q11EdgeS000G009082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P03AtanH5_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 5 1 = q11EdgeS000G009082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-414352814525690329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH6)) = q11EdgeS000G009082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P03AtanDown ^ 2) 5 0 q11EdgeS000G009082P03AtanH6 q11EdgeS000G009082P03AtanH5 q11EdgeS000G009082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dffb9b59b49c2d9b : q11EdgeS000G009082P03AtanH4 = N3.frac (51942302136235366137695) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanH4_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 4 2 = q11EdgeS000G009082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH4 = N3.frac (51942302136235366137695) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dffb9b59b49c2d9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-414352814525690329 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-414352814525690329 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH5) = N3.frac (-414352814525690329) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-414352814525690329 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51942302136235366137695 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH5)) = N3.frac (51942302136235366137695) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51942302136235366137695 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51942302136235366137695 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH5)) = q11EdgeS000G009082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P03AtanDown ^ 2) 4 1 q11EdgeS000G009082P03AtanH5 q11EdgeS000G009082P03AtanH4 q11EdgeS000G009082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4664c1944fa3fd13 : q11EdgeS000G009082P03AtanH3 = N3.frac (2207623117580950040703464684541997156685099599) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanH3_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 3 3 = q11EdgeS000G009082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH3 = N3.frac (2207623117580950040703464684541997156685099599) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4664c1944fa3fd13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P03AtanH4 = N3.frac (51942302136235366137695) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dffb9b59b49c2d9b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-414352814525690329 : Int) * (51942302136235366137695 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-21522439083092901224489207170090343851655 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH4) = N3.frac (-21522439083092901224489207170090343851655) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-21522439083092901224489207170090343851655 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207623117580950040703464684541997156685099599 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH4)) = N3.frac (2207623117580950040703464684541997156685099599) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207623117580950040703464684541997156685099599 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207623117580950040703464684541997156685099599 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH4)) = q11EdgeS000G009082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P03AtanDown ^ 2) 3 2 q11EdgeS000G009082P03AtanH4 q11EdgeS000G009082P03AtanH3 q11EdgeS000G009082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_abdee99ae42434dd : q11EdgeS000G009082P03AtanH2 = N3.frac (72976844452049222153431453032570511764171754944428880218519527042093) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanH2_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 2 4 = q11EdgeS000G009082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH2 = N3.frac (72976844452049222153431453032570511764171754944428880218519527042093) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_abdee99ae42434dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P03AtanH3 = N3.frac (2207623117580950040703464684541997156685099599) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4664c1944fa3fd13
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-414352814525690329 : Int) * (2207623117580950040703464684541997156685099599 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-914734852181645645148030442619566564509233630330776143596078071 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH3) = N3.frac (-914734852181645645148030442619566564509233630330776143596078071) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-914734852181645645148030442619566564509233630330776143596078071 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72976844452049222153431453032570511764171754944428880218519527042093 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH3)) = N3.frac (72976844452049222153431453032570511764171754944428880218519527042093) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72976844452049222153431453032570511764171754944428880218519527042093 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72976844452049222153431453032570511764171754944428880218519527042093 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH3)) = q11EdgeS000G009082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P03AtanDown ^ 2) 2 3 q11EdgeS000G009082P03AtanH3 q11EdgeS000G009082P03AtanH2 q11EdgeS000G009082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb95ea6c3e417a8e : q11EdgeS000G009082P03AtanH1 = N3.frac (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanH1_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 1 5 = q11EdgeS000G009082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH1 = N3.frac (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cb95ea6c3e417a8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P03AtanH2 = N3.frac (72976844452049222153431453032570511764171754944428880218519527042093) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_abdee99ae42434dd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-414352814525690329 : Int) * (72976844452049222153431453032570511764171754944428880218519527042093 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-30238160893910104635165042638185894226544711085548340410656695703015453063384266018597 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH2) = N3.frac (-30238160893910104635165042638185894226544711085548340410656695703015453063384266018597) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-30238160893910104635165042638185894226544711085548340410656695703015453063384266018597 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH2)) = N3.frac (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH2)) = q11EdgeS000G009082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P03AtanDown ^ 2) 1 4 q11EdgeS000G009082P03AtanH2 q11EdgeS000G009082P03AtanH1 q11EdgeS000G009082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea9ffe6d4e3fa288 : q11EdgeS000G009082P03AtanH0 = N3.frac (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanH0_exact : hsum (-q11EdgeS000G009082P03AtanDown ^ 2) 0 6 = q11EdgeS000G009082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge8 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (-414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P03AtanH0 = N3.frac (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ea9ffe6d4e3fa288
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P03AtanH1 = N3.frac (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cb95ea6c3e417a8e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-414352814525690329 : Int) * (574378099892409661584831331566939884421800309459851065303325236615896203596412664474661083 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-237995182292338052821298261551437214579940434535678288381581494159317957522703829728762808244788758885766307 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH1) = N3.frac (-237995182292338052821298261551437214579940434535678288381581494159317957522703829728762808244788758885766307) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-237995182292338052821298261551437214579940434535678288381581494159317957522703829728762808244788758885766307 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH1)) = N3.frac (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P03AtanDown ^ 2)) * q11EdgeS000G009082P03AtanH1)) = q11EdgeS000G009082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P03AtanDown ^ 2) 0 5 q11EdgeS000G009082P03AtanH1 q11EdgeS000G009082P03AtanH0 q11EdgeS000G009082P03AtanH1_exact hBridge33
theorem q11EdgeS000G009082P03AtanP0_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c29d60b6547346d : q11EdgeS000G009082P03AtanP1 = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanP1_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP1 = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9c29d60b6547346d
  have hBridge2 : q11EdgeS000G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge10 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (414352814525690329 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03AtanP0 * (q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (414352814525690329 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (414352814525690329 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P03AtanP0 * (q11EdgeS000G009082P03AtanDown ^ 2)) = q11EdgeS000G009082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03AtanDown ^ 2) 0 q11EdgeS000G009082P03AtanP0 q11EdgeS000G009082P03AtanP1 q11EdgeS000G009082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_93651e3d4dcd7740 : q11EdgeS000G009082P03AtanP2 = N3.frac (171688254905361130503821934004128241) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanP2_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP2 = N3.frac (171688254905361130503821934004128241) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_93651e3d4dcd7740
  have hBridge2 : q11EdgeS000G009082P03AtanP1 = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9c29d60b6547346d
  have hBridge3 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge10 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (414352814525690329 : Int) * (414352814525690329 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (171688254905361130503821934004128241 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03AtanP1 * (q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (171688254905361130503821934004128241) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171688254905361130503821934004128241 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (171688254905361130503821934004128241 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P03AtanP1 * (q11EdgeS000G009082P03AtanDown ^ 2)) = q11EdgeS000G009082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03AtanDown ^ 2) 1 q11EdgeS000G009082P03AtanP1 q11EdgeS000G009082P03AtanP2 q11EdgeS000G009082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa5acc7d2be831a9 : q11EdgeS000G009082P03AtanP3 = N3.frac (71139511641040543317115012667898912519266636369481289) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanP3_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP3 = N3.frac (71139511641040543317115012667898912519266636369481289) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_aa5acc7d2be831a9
  have hBridge2 : q11EdgeS000G009082P03AtanP2 = N3.frac (171688254905361130503821934004128241) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_93651e3d4dcd7740
  have hBridge3 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge10 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171688254905361130503821934004128241 : Int) * (414352814525690329 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (71139511641040543317115012667898912519266636369481289 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03AtanP2 * (q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (71139511641040543317115012667898912519266636369481289) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71139511641040543317115012667898912519266636369481289 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (71139511641040543317115012667898912519266636369481289 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P03AtanP2 * (q11EdgeS000G009082P03AtanDown ^ 2)) = q11EdgeS000G009082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03AtanDown ^ 2) 2 q11EdgeS000G009082P03AtanP2 q11EdgeS000G009082P03AtanP3 q11EdgeS000G009082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e050751953e0c516 : q11EdgeS000G009082P03AtanP4 = N3.frac (29476856872448260291013432979302504210124907057004812729293230373754081) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanP4_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP4 = N3.frac (29476856872448260291013432979302504210124907057004812729293230373754081) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e050751953e0c516
  have hBridge2 : q11EdgeS000G009082P03AtanP3 = N3.frac (71139511641040543317115012667898912519266636369481289) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_aa5acc7d2be831a9
  have hBridge3 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge10 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71139511641040543317115012667898912519266636369481289 : Int) * (414352814525690329 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (29476856872448260291013432979302504210124907057004812729293230373754081 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03AtanP3 * (q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (29476856872448260291013432979302504210124907057004812729293230373754081) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29476856872448260291013432979302504210124907057004812729293230373754081 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (29476856872448260291013432979302504210124907057004812729293230373754081 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P03AtanP3 * (q11EdgeS000G009082P03AtanDown ^ 2)) = q11EdgeS000G009082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03AtanDown ^ 2) 3 q11EdgeS000G009082P03AtanP3 q11EdgeS000G009082P03AtanP4 q11EdgeS000G009082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_902969c2faf12f35 : q11EdgeS000G009082P03AtanP5 = N3.frac (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanP5_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP5 = N3.frac (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_902969c2faf12f35
  have hBridge2 : q11EdgeS000G009082P03AtanP4 = N3.frac (29476856872448260291013432979302504210124907057004812729293230373754081) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e050751953e0c516
  have hBridge3 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge10 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29476856872448260291013432979302504210124907057004812729293230373754081 : Int) * (414352814525690329 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03AtanP4 * (q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P03AtanP4 * (q11EdgeS000G009082P03AtanDown ^ 2)) = q11EdgeS000G009082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03AtanDown ^ 2) 4 q11EdgeS000G009082P03AtanP4 q11EdgeS000G009082P03AtanP5 q11EdgeS000G009082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_222b06caea13fdca : q11EdgeS000G009082P03AtanP6 = N3.frac (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanP6_exact : (q11EdgeS000G009082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P03AtanP6 = N3.frac (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_222b06caea13fdca
  have hBridge2 : q11EdgeS000G009082P03AtanP5 = N3.frac (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_902969c2faf12f35
  have hBridge3 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (643702427 : Int) * (643702427 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (414352814525690329 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P03AtanDown ^ 2) = (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanDown) := pow_two q11EdgeS000G009082P03AtanDown
  have hBridge10 : (q11EdgeS000G009082P03AtanDown ^ 2) = N3.frac (414352814525690329) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12213818608469874308149111854634883703021086159302850087816951994760821418985509805982649 : Int) * (414352814525690329 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P03AtanP5 * (q11EdgeS000G009082P03AtanDown ^ 2)) = N3.frac (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P03AtanP5 * (q11EdgeS000G009082P03AtanDown ^ 2)) = q11EdgeS000G009082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P03AtanDown ^ 2) 5 q11EdgeS000G009082P03AtanP5 q11EdgeS000G009082P03AtanP6 q11EdgeS000G009082P03AtanP5_exact hBridge19
def q11EdgeS000G009082P03AtanSeries : QI := ⟨((321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Rat) / (45045 * 2 ^ 468)), ((321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G009082P03AtanShifted : QI := ⟨((321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Rat) / (45045 * 2 ^ 468)), ((321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G009082P03AtanPositive : QI := ⟨((1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017 : Rat) / (859165191650390625 * 2 ^ 468)), ((1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G009082P03AtanValue : QI := ⟨((1716809888557 : Rat) / 1099511627776), ((1716809888559 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_39a026588814fe9e : q11EdgeS000G009082P03AtanSeries.lo = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc118da4bc418e93 : q11EdgeS000G009082P03AtanSeries.hi = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanSeries_exact : atser q11EdgeS000G009082P03AtanRatio = q11EdgeS000G009082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P03AtanRatio q11EdgeS000G009082P03AtanDown q11EdgeS000G009082P03AtanUp q11EdgeS000G009082P03AtanH0 q11EdgeS000G009082P03AtanP6 q11EdgeS000G009082P03AtanSeries
    q11EdgeS000G009082P03AtanDown_exact q11EdgeS000G009082P03AtanUp_exact q11EdgeS000G009082P03AtanH0_exact q11EdgeS000G009082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03AtanDown = N3.frac (643702427) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G009082P03AtanUp = N3.frac (10299238833) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P03AtanH0 = N3.frac (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ea9ffe6d4e3fa288
  have hBridge7 : q11EdgeS000G009082P03AtanP6 = N3.frac (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_222b06caea13fdca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (643702427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643702427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (643702427 : Int) * (8137462054129039796584228969613501362642160091532792673712381634864944954064595552771988266594978767246768925533 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (5238104073863268288240854497663920079100565583442200794156479158312792884152783672092735424822710858490213265273774368591 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanH0) = N3.frac (5238104073863268288240854497663920079100565583442200794156479158312792884152783672092735424822710858490213265273774368591) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (643702427 : Int) * (5060830116525742976440738040208276996830339540161481289128362849234231997811141501390244144464030921101521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) = N3.frac (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) / (13 : Rat)) = N3.frac (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((5238104073863268288240854497663920079100565583442200794156479158312792884152783672092735424822710858490213265273774368591 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanH0) - ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) / (13 : Rat))) = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((5238104073863268288240854497663920079100565583442200794156479158312792884152783672092735424822710858490213265273774368591 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (3257668628642313561913106898153291488347960869236009477727015880588710228472090472085324029914035318116094581091467 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (321571212458532953176504881128871937951144959699008499435185132625890953079899316638394254065873853183083417468930804569422583648805223132423523 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanH0) + ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) / (13 : Rat))) = N3.frac (321571212458532953176504881128871937951144959699008499435185132625890953079899316638394254065873853183083417468930804569422583648805223132423523) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10299238833 : Int) * 68719476736 - (643702427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G009082P03AtanUp - q11EdgeS000G009082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((321571212458532953176504881128871937951144959699008499435185132625890953079899316638394254065873853183083417468930804569422583648805223132423523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanH0) + ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P03AtanUp - q11EdgeS000G009082P03AtanDown)) = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P03AtanSeries.lo = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_39a026588814fe9e
  have hBridge52 : q11EdgeS000G009082P03AtanSeries.hi = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc118da4bc418e93
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanH0) - ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) / (13 : Rat))) = q11EdgeS000G009082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanH0) + ((q11EdgeS000G009082P03AtanDown * q11EdgeS000G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P03AtanUp - q11EdgeS000G009082P03AtanDown)) = q11EdgeS000G009082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b44743e683db4cb9 : q11EdgeS000G009082P03AtanShifted.lo = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f95283ad18594ed : q11EdgeS000G009082P03AtanShifted.hi = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanShifted_exact : atanS q11EdgeS000G009082P03AtanReduced = q11EdgeS000G009082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P03AtanReduced q11EdgeS000G009082P03AtanRatio q11EdgeS000G009082P03AtanIndex q11EdgeS000G009082P03AtanSeries q11EdgeS000G009082P03AtanShifted
    q11EdgeS000G009082P03AtanIndex_exact q11EdgeS000G009082P03AtanRatio_exact q11EdgeS000G009082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03AtanSeries.lo = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_39a026588814fe9e
  have hBridge5 : q11EdgeS000G009082P03AtanSeries.hi = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc118da4bc418e93
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P03AtanSeries.lo) = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P03AtanSeries.hi) = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P03AtanShifted.lo = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b44743e683db4cb9
  have hBridge17 : q11EdgeS000G009082P03AtanShifted.hi = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f95283ad18594ed
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P03AtanSeries.lo) = q11EdgeS000G009082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P03AtanSeries.hi) = q11EdgeS000G009082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d29cb10689373ae1 : q11EdgeS000G009082P03AtanPositive.lo = N3.frac (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52f1f7a5d9ba700f : q11EdgeS000G009082P03AtanPositive.hi = N3.frac (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P03AtanPositive_exact : atanP q11EdgeS000G009082P03AtanMagnitude = q11EdgeS000G009082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P03AtanMagnitude q11EdgeS000G009082P03AtanReduced q11EdgeS000G009082P03AtanShifted q11EdgeS000G009082P03AtanPositive
    q11EdgeS000G009082P03AtanReduced_exact q11EdgeS000G009082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03AtanMagnitude = N3.frac (185558212688890945397) (1738142918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1738142918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738142918749999999 rfl
  have hInt7 : (1 : Int) * 1738142918750000000 < (185558212688890945397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183820069770140945396 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P03AtanShifted.lo = N3.frac (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b44743e683db4cb9
  have hBridge24 : q11EdgeS000G009082P03AtanShifted.hi = N3.frac (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f95283ad18594ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (321571212489756679769422907466299354682326261054332076450261047033029516257095720840920355613332764963823659292780051343861689622064258367219043 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P03AtanShifted.hi) = N3.frac (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (321571212458532953176504858553228341459911975641177695232875118374522129274353635990174201586111969871496445917635277265157829104269776168557213 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P03AtanShifted.lo) = N3.frac (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P03AtanPositive.lo = N3.frac (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d29cb10689373ae1
  have hBridge46 : q11EdgeS000G009082P03AtanPositive.hi = N3.frac (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52f1f7a5d9ba700f
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P03AtanShifted.hi) = q11EdgeS000G009082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P03AtanShifted.lo) = q11EdgeS000G009082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P03AtanValue_exact : atanI q11EdgeS000G009082P03AtanArgument = q11EdgeS000G009082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P03AtanArgument q11EdgeS000G009082P03AtanMagnitude q11EdgeS000G009082P03AtanPositive q11EdgeS000G009082P03AtanValue
    q11EdgeS000G009082P03AtanMagnitude_exact q11EdgeS000G009082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03AtanArgument = N3.frac (185558212688890945397) (1738142918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1738142918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738142918749999999 rfl
  have hInt7 : (0 : Int) * 1738142918750000000 ≤ (185558212688890945397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185558212688890945397 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P03AtanPositive.lo = N3.frac (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d29cb10689373ae1
  have hBridge10 : q11EdgeS000G009082P03AtanPositive.hi = N3.frac (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52f1f7a5d9ba700f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716809888557 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 239479351439198758563044094398123433455514911879884914591622314674043504768039592531327224371785908240453981871911447586418956282793906435147819506099596296192 rfl
  have hInt13 : (1022438098379769389479332231430910281039405129183745616711754512713457429818753441695434784591162898993585499508385235388360025453927681324254706270483391399017 : Int) * 1099511627776 < ((1716809888557 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 415329655278713489132841724128179851543680589963319925915972205767794429893320596593238293216243687973236973843173752113902366324425037155252180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P03AtanPositive.lo) = N3.frac (1716809888557) 1099511627776 := root129_rdn_cert (1716809888557 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716809888559 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 239479355039049816302592364688097392014444090631320870074885443044059423701716058875193519851369537227751052170742578088747262999587127976870464283618725330943 rfl
  have hInt17 : (1022438098380364934804889411857891852265189518249009624843930245026493251288876064048367739714512821183492522297725086854511180208809917362251052988194779085719 : Int) * 1099511627776 ≤ (1716809888559 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 415329651678862431393293453838205892984751411211883970432709077397778510959644130249371997736660058985939903544342621611574059607631815613529535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G009082P03AtanPositive.hi) = N3.frac (1716809888559) 1099511627776 := root129_rup_cert (1716809888559 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P03AtanValue.lo = N3.frac (1716809888557) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P03AtanValue.hi = N3.frac (1716809888559) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716809888557 : Int) * 1099511627776 = (1716809888557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P03AtanPositive.lo) = q11EdgeS000G009082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716809888559 : Int) * 1099511627776 = (1716809888559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P03AtanPositive.hi) = q11EdgeS000G009082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P03 : EV := ⟨⟨((-799089567531 : Rat) / 1099511627776), ((-799089567525 : Rat) / 1099511627776)⟩, ⟨((634821998827 : Rat) / 1099511627776), ((317410999415 : Rat) / 549755813888)⟩, ⟨((1716809888557 : Rat) / 1099511627776), ((1716809888559 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P03AtU_exact : edge q11EdgeS000G009082P03U q11EdgeS000G009082Y = q11EdgeS000G009082P03 := by
  refine q11Edge082_exact q11EdgeS000G009082P03U q11EdgeS000G009082Y q11EdgeS000G009082P03LogArgument q11EdgeS000G009082P03AtanArgument q11EdgeS000G009082P03LogValue q11EdgeS000G009082P03AtanValue q11EdgeS000G009082P03
    q11EdgeS000G009082P03LogArgument_exact q11EdgeS000G009082P03AtanArgument_exact q11EdgeS000G009082P03LogValue_exact q11EdgeS000G009082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P03U = N3.frac (556674638066672836191) (312516591761257951250) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (312516591761257951250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312516591761257951249 rfl
  have hInt18 : (0 : Int) * 312516591761257951250 ≤ (556674638066672836191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556674638066672836191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P03LogValue.lo = N3.frac (634821998827) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G009082P03LogValue.hi = N3.frac (317410999415) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634821998827 : Int) * (1099511627776 : Int) = (634821998827 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) = N3.frac (634821998827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317410999415 : Int) * (549755813888 : Int) = (317410999415 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) = N3.frac (317410999415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P03AtanValue.lo = N3.frac (1716809888557) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P03AtanValue.hi = N3.frac (1716809888559) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634821998827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464689628949 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464689628949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556674638066672836191 : Int) * (-464689628949 : Int) * (343615626514428400752310353920000 : Int) = (-258680931008521070972573248493259 : Int) * 312516591761257951250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) - (1 : Rat))) = N3.frac (-258680931008521070972573248493259) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1716809888557 : Int) * (4295195331430355009403879424 : Int) = (111902285648824732715390625 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.lo) = N3.frac (111902285648824732715390625) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258680931008521070972573248493259 : Int) * 4295195331430355009403879424 + (111902285648824732715390625 : Int) * 343615626514428400752310353920000) * (343615626514428400752310353920000 : Int) = (-249728748156615092355341998493259 : Int) * 343615626514428400752310353920000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.lo)) = N3.frac (-249728748156615092355341998493259) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317410999415 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232344814473 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232344814473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312516591761257951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171807813257214200376155176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556674638066672836191 : Int) * (-232344814473 : Int) * (171807813257214200376155176960000 : Int) = (-129340465503425523529186614992343 : Int) * 312516591761257951250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) - (1 : Rat))) = N3.frac (-129340465503425523529186614992343) (171807813257214200376155176960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1716809888559 : Int) * (4295195331430355009403879424 : Int) = (111902285648955093434296875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.hi) = N3.frac (111902285648955093434296875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171807813257214200376155176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171807813257214200376155176960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129340465503425523529186614992343 : Int) * 4295195331430355009403879424 + (111902285648955093434296875 : Int) * 171807813257214200376155176960000) * (171807813257214200376155176960000 : Int) = (-124864374077467319791814739992343 : Int) * 171807813257214200376155176960000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.hi)) = N3.frac (-124864374077467319791814739992343) (171807813257214200376155176960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343615626514428400752310353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-799089567531 : Int) * 343615626514428400752310353920000 ≤ (-249728748156615092355341998493259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165588110916981190526208118358016 rfl
  have hInt80 : (-249728748156615092355341998493259 : Int) * 1099511627776 < ((-799089567531 : Int)+1) * 343615626514428400752310353920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178027515597447210226102235561983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.lo))) = N3.frac (-799089567531) 1099511627776 := root129_rdn_cert (-799089567531 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171807813257214200376155176960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-799089567525 : Int)-1) * 171807813257214200376155176960000 < (-124864374077467319791814739992343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147593670385580669621141694840831 rfl
  have hInt84 : (-124864374077467319791814739992343 : Int) * 1099511627776 ≤ (-799089567525 : Int) * 171807813257214200376155176960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24214142871633530755013482119168 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.hi))) = N3.frac (-799089567525) 1099511627776 := root129_rup_cert (-799089567525 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P03.g.lo = N3.frac (-799089567531) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-799089567531 : Int) * 1099511627776 = (-799089567531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.lo))) = q11EdgeS000G009082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P03.g.hi = N3.frac (-799089567525) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-799089567525 : Int) * 1099511627776 = (-799089567525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P03AtanValue.hi))) = q11EdgeS000G009082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P03.l.lo = N3.frac (634821998827) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634821998827 : Int) * 1099511627776 = (634821998827 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.lo) = q11EdgeS000G009082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P03.l.hi = N3.frac (317410999415) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317410999415 : Int) * 549755813888 = (317410999415 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P03LogValue.hi) = q11EdgeS000G009082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P03.a.lo = N3.frac (1716809888557) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716809888557 : Int) * 1099511627776 = (1716809888557 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P03AtanValue.lo = q11EdgeS000G009082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P03.a.hi = N3.frac (1716809888559) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716809888559 : Int) * 1099511627776 = (1716809888559 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P03AtanValue.hi = q11EdgeS000G009082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P03_exact : edge (q11EdgeS000G009082X - pinnedEdge 3) q11EdgeS000G009082Y = q11EdgeS000G009082P03 := by
  rw [q11EdgeS000G009082P03U_exact]
  exact q11EdgeS000G009082P03AtU_exact

end Li2Lean.P0.Q11Data
end
