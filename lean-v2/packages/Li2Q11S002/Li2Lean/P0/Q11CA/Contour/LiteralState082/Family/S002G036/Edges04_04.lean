/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P04U : Rat := ((8245870937193133307099 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082P04LogArgument : Rat := ((69046733759599804209088480237836996643795801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082P04AtanArgument : Rat := ((8245870937193133307099 : Rat) / 1025839288950000000000)
theorem q11EdgeS002G036082P04U_exact : q11EdgeS002G036082X - pinnedEdge 4 = q11EdgeS002G036082P04U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (24 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (8245870937193133307099 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 4) = N3.frac (8245870937193133307099) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P04U = N3.frac (8245870937193133307099) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8245870937193133307099 : Int) * 5040134484344442005000 = (8245870937193133307099 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 4) = q11EdgeS002G036082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P04LogArgument_exact : q11EdgeS002G036082P04U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P04LogArgument := by
  have hBridge1 : q11EdgeS002G036082P04U = N3.frac (8245870937193133307099) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8245870937193133307099 : Int) * (8245870937193133307099 : Int) * (25402955620278014310395841134808420025000000 : Int) = (67994387512846362616985980237836996643795801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082P04U * q11EdgeS002G036082P04U) = N3.frac (67994387512846362616985980237836996643795801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04U ^ 2) = (q11EdgeS002G036082P04U * q11EdgeS002G036082P04U) := pow_two q11EdgeS002G036082P04U
  have hBridge8 : (q11EdgeS002G036082P04U ^ 2) = N3.frac (67994387512846362616985980237836996643795801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((67994387512846362616985980237836996643795801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (69046733759599804209088480237836996643795801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P04U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (69046733759599804209088480237836996643795801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P04LogArgument = N3.frac (69046733759599804209088480237836996643795801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69046733759599804209088480237836996643795801 : Int) * 25402955620278014310395841134808420025000000 = (69046733759599804209088480237836996643795801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P04U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P04AtanArgument_exact : q11EdgeS002G036082P04U / q11EdgeS002G036082Y = q11EdgeS002G036082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P04U = N3.frac (8245870937193133307099) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8245870937193133307099 : Int) * 1008026896868888401 * (1025839288950000000000 : Int) = (8245870937193133307099 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P04U / q11EdgeS002G036082Y) = N3.frac (8245870937193133307099) (1025839288950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P04AtanArgument = N3.frac (8245870937193133307099) (1025839288950000000000) := rfl
  have hInt10 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8245870937193133307099 : Int) * 1025839288950000000000 = (8245870937193133307099 : Int) * 1025839288950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P04U / q11EdgeS002G036082Y) = q11EdgeS002G036082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P04LogK : Int := 2
def q11EdgeS002G036082P04LogDown : Rat := ((186783596571 : Rat) / 274877906944)
def q11EdgeS002G036082P04LogUp : Rat := ((747134386285 : Rat) / 1099511627776)
def q11EdgeS002G036082P04LogY : Rat := ((-88094310373 : Rat) / 461661503515)
theorem q11EdgeS002G036082P04LogK_exact : logRed q11EdgeS002G036082P04LogArgument = q11EdgeS002G036082P04LogK := by
  have hBridge1 : q11EdgeS002G036082P04LogArgument = N3.frac (69046733759599804209088480237836996643795801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6252939337429043327830048052062602058155799 : Int) * 69046733759599804209088480237836996643795801 + (16995858438682989191519351542186636003324208 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P04LogArgument.num = (69046733759599804209088480237836996643795801 : Int) ∧ q11EdgeS002G036082P04LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (-6252939337429043327830048052062602058155799) (16995858438682989191519351542186636003324208) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69046733759599804209088480237836996643795801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69046733759599804209088480237836996643795801 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69046733759599804209088480237836996643795801 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50805911240556028620791682269616840050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69046733759599804209088480237836996643795801 : Int) * 1 * (50805911240556028620791682269616840050000000 : Int) = (69046733759599804209088480237836996643795801 : Int) * 25402955620278014310395841134808420025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P04LogArgument / pow2z (1 : Int)) = N3.frac (69046733759599804209088480237836996643795801) (50805911240556028620791682269616840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50805911240556028620791682269616840050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50805911240556028620791682269616840049999999 rfl
  have hInt41 : (4 : Int) * 50805911240556028620791682269616840050000000 < (69046733759599804209088480237836996643795801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3916556316575298144098711635043629731387402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69046733759599804209088480237836996643795801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G036082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G036082P04LogDown_exact : rdn (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK) = q11EdgeS002G036082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogArgument = N3.frac (69046733759599804209088480237836996643795801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69046733759599804209088480237836996643795801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (69046733759599804209088480237836996643795801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK) = N3.frac (69046733759599804209088480237836996643795801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101611822481112057241583364539233680100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747134386284 : Int) * 101611822481112057241583364539233680100000000 ≤ (69046733759599804209088480237836996643795801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9261923242706170069959783998686260463768576 rfl
  have hInt18 : (69046733759599804209088480237836996643795801 : Int) * 1099511627776 < ((747134386284 : Int)+1) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92349899238405887171623580540547419636231423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK)) = N3.frac (747134386284) 1099511627776 := root129_rdn_cert (747134386284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P04LogDown = N3.frac (186783596571) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747134386284 : Int) * 274877906944 = (186783596571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK)) = q11EdgeS002G036082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P04LogUp_exact : rup (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK) = q11EdgeS002G036082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogArgument = N3.frac (69046733759599804209088480237836996643795801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69046733759599804209088480237836996643795801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (69046733759599804209088480237836996643795801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK) = N3.frac (69046733759599804209088480237836996643795801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101611822481112057241583364539233680100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747134386285 : Int)-1) * 101611822481112057241583364539233680100000000 < (69046733759599804209088480237836996643795801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9261923242706170069959783998686260463768575 rfl
  have hInt18 : (69046733759599804209088480237836996643795801 : Int) * 1099511627776 ≤ (747134386285 : Int) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92349899238405887171623580540547419636231424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK)) = N3.frac (747134386285) 1099511627776 := root129_rup_cert (747134386285 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P04LogUp = N3.frac (747134386285) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747134386285 : Int) * 1099511627776 = (747134386285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P04LogArgument / pow2z q11EdgeS002G036082P04LogK)) = q11EdgeS002G036082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P04LogY_exact : logCoordinate q11EdgeS002G036082P04LogDown = q11EdgeS002G036082P04LogY := by
  have hBridge1 : q11EdgeS002G036082P04LogDown = N3.frac (186783596571) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186783596571 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88094310373 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P04LogDown - (1 : Rat)) = N3.frac (-88094310373) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((186783596571 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461661503515 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P04LogDown + (1 : Rat)) = N3.frac (461661503515) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88094310373 : Int) * 274877906944 * (461661503515 : Int) = (-88094310373 : Int) * 274877906944 * (461661503515 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P04LogDown - (1 : Rat)) / (q11EdgeS002G036082P04LogDown + (1 : Rat))) = N3.frac (-88094310373) (461661503515) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P04LogDown = ((q11EdgeS002G036082P04LogDown - (1 : Rat)) / (q11EdgeS002G036082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P04LogDown = N3.frac (-88094310373) (461661503515) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt23 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88094310373 : Int) * 461661503515 = (-88094310373 : Int) * 461661503515 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P04LogDown = q11EdgeS002G036082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P04LogH0 : Rat := ((308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212 : Rat) / 304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125)
def q11EdgeS002G036082P04LogH1 : Rat := ((487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303 : Rat) / 1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125)
def q11EdgeS002G036082P04LogH2 : Rat := ((1377771648348269951877328779086717662575360321277338160181482658546155232 : Rat) / 6709268994219948950917489902807617542602419748816652094934251117671828125)
def q11EdgeS002G036082P04LogH3 : Rat := ((4628226515936860663584822193385704148926426781183 : Rat) / 31479504017217251060915117121378627510986516833125)
def q11EdgeS002G036082P04LogH4 : Rat := ((2414290249785884029499636 : Rat) / 21100003038945305378167275)
def q11EdgeS002G036082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P04LogP1 : Rat := ((7760607520094455399129 : Rat) / 213131343827730357355225)
def q11EdgeS002G036082P04LogP2 : Rat := ((60227029080946612961579159522584618693958641 : Rat) / 45424969721814215095115609121758481256834800625)
def q11EdgeS002G036082P04LogP3 : Rat := ((467398334798541741338355398842676445927502099161994458136673423689 : Rat) / 9681484840144226480400418330169722283697575395117824090814215177015625)
def q11EdgeS002G036082P04LogP4 : Rat := ((3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881 : Rat) / 2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625)
def q11EdgeS002G036082P04LogP5 : Rat := ((28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649 : Rat) / 439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625)
def q11EdgeS002G036082P04LogP6 : Rat := ((218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721 : Rat) / 93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625)
theorem q11EdgeS002G036082P04LogH6_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 6 0 = q11EdgeS002G036082P04LogH6 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P04LogH5_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 5 1 = q11EdgeS002G036082P04LogH5 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7760607520094455399129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 213131343827730357355225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH6)) = q11EdgeS002G036082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 5 0 q11EdgeS002G036082P04LogH6 q11EdgeS002G036082P04LogH5 q11EdgeS002G036082P04LogH6_exact hBridge32
theorem q11EdgeS002G036082P04LogH4_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 4 2 = q11EdgeS002G036082P04LogH4 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH4 = N3.frac (2414290249785884029499636) (21100003038945305378167275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2344444782105033930907475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7760607520094455399129 : Int) * (1 : Int) * (2344444782105033930907475 : Int) = (7760607520094455399129 : Int) * 213131343827730357355225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH5) = N3.frac (7760607520094455399129) (2344444782105033930907475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2344444782105033930907475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21100003038945305378167275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2344444782105033930907475 + (7760607520094455399129 : Int) * 9) * (21100003038945305378167275 : Int) = (2414290249785884029499636 : Int) * 9 * 2344444782105033930907475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH5)) = N3.frac (2414290249785884029499636) (21100003038945305378167275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21100003038945305378167275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21100003038945305378167275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2414290249785884029499636 : Int) * 21100003038945305378167275 = (2414290249785884029499636 : Int) * 21100003038945305378167275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH5)) = q11EdgeS002G036082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 4 1 q11EdgeS002G036082P04LogH5 q11EdgeS002G036082P04LogH4 q11EdgeS002G036082P04LogH5_exact hBridge32
theorem q11EdgeS002G036082P04LogH3_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 3 3 = q11EdgeS002G036082P04LogH3 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH3 = N3.frac (4628226515936860663584822193385704148926426781183) (31479504017217251060915117121378627510986516833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P04LogH4 = N3.frac (2414290249785884029499636) (21100003038945305378167275) := rfl
  have hInt19 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21100003038945305378167275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4497072002459607294416445303054089644426645261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7760607520094455399129 : Int) * (2414290249785884029499636 : Int) * (4497072002459607294416445303054089644426645261875 : Int) = (18736359068179052738339555761659214928540217044 : Int) * 213131343827730357355225 * 21100003038945305378167275 := rfl
  have hBridge23 : ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH4) = N3.frac (18736359068179052738339555761659214928540217044) (4497072002459607294416445303054089644426645261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4497072002459607294416445303054089644426645261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31479504017217251060915117121378627510986516833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4497072002459607294416445303054089644426645261875 + (18736359068179052738339555761659214928540217044 : Int) * 7) * (31479504017217251060915117121378627510986516833125 : Int) = (4628226515936860663584822193385704148926426781183 : Int) * 7 * 4497072002459607294416445303054089644426645261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH4)) = N3.frac (4628226515936860663584822193385704148926426781183) (31479504017217251060915117121378627510986516833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31479504017217251060915117121378627510986516833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31479504017217251060915117121378627510986516833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4628226515936860663584822193385704148926426781183 : Int) * 31479504017217251060915117121378627510986516833125 = (4628226515936860663584822193385704148926426781183 : Int) * 31479504017217251060915117121378627510986516833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH4)) = q11EdgeS002G036082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 3 2 q11EdgeS002G036082P04LogH4 q11EdgeS002G036082P04LogH3 q11EdgeS002G036082P04LogH4_exact hBridge32
theorem q11EdgeS002G036082P04LogH2_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 2 4 = q11EdgeS002G036082P04LogH2 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH2 = N3.frac (1377771648348269951877328779086717662575360321277338160181482658546155232) (6709268994219948950917489902807617542602419748816652094934251117671828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P04LogH3 = N3.frac (4628226515936860663584822193385704148926426781183) (31479504017217251060915117121378627510986516833125) := rfl
  have hInt19 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31479504017217251060915117121378627510986516833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7760607520094455399129 : Int) * (4628226515936860663584822193385704148926426781183 : Int) * (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) = (35917849504280161693830798525194154054876371514007741194632435011789607 : Int) * 213131343827730357355225 * 31479504017217251060915117121378627510986516833125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH3) = N3.frac (35917849504280161693830798525194154054876371514007741194632435011789607) (6709268994219948950917489902807617542602419748816652094934251117671828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6709268994219948950917489902807617542602419748816652094934251117671828125 + (35917849504280161693830798525194154054876371514007741194632435011789607 : Int) * 5) * (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) = (1377771648348269951877328779086717662575360321277338160181482658546155232 : Int) * 5 * 6709268994219948950917489902807617542602419748816652094934251117671828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH3)) = N3.frac (1377771648348269951877328779086717662575360321277338160181482658546155232) (6709268994219948950917489902807617542602419748816652094934251117671828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1377771648348269951877328779086717662575360321277338160181482658546155232 : Int) * 6709268994219948950917489902807617542602419748816652094934251117671828125 = (1377771648348269951877328779086717662575360321277338160181482658546155232 : Int) * 6709268994219948950917489902807617542602419748816652094934251117671828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH3)) = q11EdgeS002G036082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 2 3 q11EdgeS002G036082P04LogH3 q11EdgeS002G036082P04LogH2 q11EdgeS002G036082P04LogH3_exact hBridge32
theorem q11EdgeS002G036082P04LogH1_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 1 5 = q11EdgeS002G036082P04LogH1 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH1 = N3.frac (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303) (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P04LogH2 = N3.frac (1377771648348269951877328779086717662575360321277338160181482658546155232) (6709268994219948950917489902807617542602419748816652094934251117671828125) := rfl
  have hInt19 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6709268994219948950917489902807617542602419748816652094934251117671828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7760607520094455399129 : Int) * (1377771648348269951877328779086717662575360321277338160181482658546155232 : Int) * (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) = (10692345015144517338482591912394010536974158060935616136674619531685529040134513755306951592928 : Int) * 213131343827730357355225 * 6709268994219948950917489902807617542602419748816652094934251117671828125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH2) = N3.frac (10692345015144517338482591912394010536974158060935616136674619531685529040134513755306951592928) (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 + (10692345015144517338482591912394010536974158060935616136674619531685529040134513755306951592928 : Int) * 3) * (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) = (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303 : Int) * 3 * 1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH2)) = N3.frac (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303) (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303 : Int) * 1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 = (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303 : Int) * 1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH2)) = q11EdgeS002G036082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 1 4 q11EdgeS002G036082P04LogH2 q11EdgeS002G036082P04LogH1 q11EdgeS002G036082P04LogH2_exact hBridge32
theorem q11EdgeS002G036082P04LogH0_exact : hsum (q11EdgeS002G036082P04LogY ^ 2) 0 6 = q11EdgeS002G036082P04LogH0 := by
  have hBridge1 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt2 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge6 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge8 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P04LogH0 = N3.frac (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212) (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P04LogH1 = N3.frac (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303) (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125) := rfl
  have hInt19 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7760607520094455399129 : Int) * (487344183961752043831314280349333263326881943960140706496642205787275052749332024096595541827303 : Int) * (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) = (3782086938927868593141971305332642243059773907385863239507772858281254677520806799957603253427627580671939918854619087 : Int) * 213131343827730357355225 * 1429955516839822579478495065310817758369723357697615271079902758766768571127592531023865770703125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH1) = N3.frac (3782086938927868593141971305332642243059773907385863239507772858281254677520806799957603253427627580671939918854619087) (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 + (3782086938927868593141971305332642243059773907385863239507772858281254677520806799957603253427627580671939918854619087 : Int) * 1) * (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) = (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212 : Int) * 1 * 304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH1)) = N3.frac (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212) (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212 : Int) * 304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 = (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212 : Int) * 304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P04LogY ^ 2) * q11EdgeS002G036082P04LogH1)) = q11EdgeS002G036082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 0 5 q11EdgeS002G036082P04LogH1 q11EdgeS002G036082P04LogH0 q11EdgeS002G036082P04LogH1_exact hBridge32
theorem q11EdgeS002G036082P04LogP0_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P04LogP0 := by
  have hBridge1 : q11EdgeS002G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P04LogP1_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P04LogP1 := by
  have hBridge1 : q11EdgeS002G036082P04LogP1 = N3.frac (7760607520094455399129) (213131343827730357355225) := rfl
  have hBridge2 : q11EdgeS002G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt4 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge8 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge10 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7760607520094455399129 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 1 * 213131343827730357355225 := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogP0 * (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7760607520094455399129 : Int) * 213131343827730357355225 = (7760607520094455399129 : Int) * 213131343827730357355225 := rfl
  have hBridge19 : (q11EdgeS002G036082P04LogP0 * (q11EdgeS002G036082P04LogY ^ 2)) = q11EdgeS002G036082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 0 q11EdgeS002G036082P04LogP0 q11EdgeS002G036082P04LogP1 q11EdgeS002G036082P04LogP0_exact hBridge19
theorem q11EdgeS002G036082P04LogP2_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P04LogP2 := by
  have hBridge1 : q11EdgeS002G036082P04LogP2 = N3.frac (60227029080946612961579159522584618693958641) (45424969721814215095115609121758481256834800625) := rfl
  have hBridge2 : q11EdgeS002G036082P04LogP1 = N3.frac (7760607520094455399129) (213131343827730357355225) := rfl
  have hBridge3 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt4 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge8 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge10 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge9.trans hBridge8
  have hInt11 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45424969721814215095115609121758481256834800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7760607520094455399129 : Int) * (7760607520094455399129 : Int) * (45424969721814215095115609121758481256834800625 : Int) = (60227029080946612961579159522584618693958641 : Int) * 213131343827730357355225 * 213131343827730357355225 := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogP1 * (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (60227029080946612961579159522584618693958641) (45424969721814215095115609121758481256834800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45424969721814215095115609121758481256834800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45424969721814215095115609121758481256834800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60227029080946612961579159522584618693958641 : Int) * 45424969721814215095115609121758481256834800625 = (60227029080946612961579159522584618693958641 : Int) * 45424969721814215095115609121758481256834800625 := rfl
  have hBridge19 : (q11EdgeS002G036082P04LogP1 * (q11EdgeS002G036082P04LogY ^ 2)) = q11EdgeS002G036082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 1 q11EdgeS002G036082P04LogP1 q11EdgeS002G036082P04LogP2 q11EdgeS002G036082P04LogP1_exact hBridge19
theorem q11EdgeS002G036082P04LogP3_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P04LogP3 := by
  have hBridge1 : q11EdgeS002G036082P04LogP3 = N3.frac (467398334798541741338355398842676445927502099161994458136673423689) (9681484840144226480400418330169722283697575395117824090814215177015625) := rfl
  have hBridge2 : q11EdgeS002G036082P04LogP2 = N3.frac (60227029080946612961579159522584618693958641) (45424969721814215095115609121758481256834800625) := rfl
  have hBridge3 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt4 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge8 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge10 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge9.trans hBridge8
  have hInt11 : (45424969721814215095115609121758481256834800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9681484840144226480400418330169722283697575395117824090814215177015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60227029080946612961579159522584618693958641 : Int) * (7760607520094455399129 : Int) * (9681484840144226480400418330169722283697575395117824090814215177015625 : Int) = (467398334798541741338355398842676445927502099161994458136673423689 : Int) * 45424969721814215095115609121758481256834800625 * 213131343827730357355225 := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogP2 * (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (467398334798541741338355398842676445927502099161994458136673423689) (9681484840144226480400418330169722283697575395117824090814215177015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9681484840144226480400418330169722283697575395117824090814215177015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9681484840144226480400418330169722283697575395117824090814215177015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467398334798541741338355398842676445927502099161994458136673423689 : Int) * 9681484840144226480400418330169722283697575395117824090814215177015625 = (467398334798541741338355398842676445927502099161994458136673423689 : Int) * 9681484840144226480400418330169722283697575395117824090814215177015625 := rfl
  have hBridge19 : (q11EdgeS002G036082P04LogP2 * (q11EdgeS002G036082P04LogY ^ 2)) = q11EdgeS002G036082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 2 q11EdgeS002G036082P04LogP2 q11EdgeS002G036082P04LogP3 q11EdgeS002G036082P04LogP2_exact hBridge19
theorem q11EdgeS002G036082P04LogP4_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P04LogP4 := by
  have hBridge1 : q11EdgeS002G036082P04LogP4 = N3.frac (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881) (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625) := rfl
  have hBridge2 : q11EdgeS002G036082P04LogP3 = N3.frac (467398334798541741338355398842676445927502099161994458136673423689) (9681484840144226480400418330169722283697575395117824090814215177015625) := rfl
  have hBridge3 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt4 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge8 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge10 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge9.trans hBridge8
  have hInt11 : (9681484840144226480400418330169722283697575395117824090814215177015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467398334798541741338355398842676445927502099161994458136673423689 : Int) * (7760607520094455399129 : Int) * (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 : Int) = (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881 : Int) * 9681484840144226480400418330169722283697575395117824090814215177015625 * 213131343827730357355225 := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogP3 * (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881) (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881 : Int) * 2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 = (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881 : Int) * 2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 := rfl
  have hBridge19 : (q11EdgeS002G036082P04LogP3 * (q11EdgeS002G036082P04LogY ^ 2)) = q11EdgeS002G036082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 3 q11EdgeS002G036082P04LogP3 q11EdgeS002G036082P04LogP4 q11EdgeS002G036082P04LogP3_exact hBridge19
theorem q11EdgeS002G036082P04LogP5_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P04LogP5 := by
  have hBridge1 : q11EdgeS002G036082P04LogP5 = N3.frac (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649) (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625) := rfl
  have hBridge2 : q11EdgeS002G036082P04LogP4 = N3.frac (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881) (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625) := rfl
  have hBridge3 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt4 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge8 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge10 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge9.trans hBridge8
  have hInt11 : (2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3627295031917189019129962002676355161025983153951049287388124482635985111146871418566881 : Int) * (7760607520094455399129 : Int) * (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 : Int) = (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649 : Int) * 2063427874227738209925678304921814947142457947615606451774751455651902700039816062083500390625 * 213131343827730357355225 := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogP4 * (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649) (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649 : Int) * 439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 = (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649 : Int) * 439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 := rfl
  have hBridge19 : (q11EdgeS002G036082P04LogP4 * (q11EdgeS002G036082P04LogY ^ 2)) = q11EdgeS002G036082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 4 q11EdgeS002G036082P04LogP4 q11EdgeS002G036082P04LogP5 q11EdgeS002G036082P04LogP4_exact hBridge19
theorem q11EdgeS002G036082P04LogP6_exact : (q11EdgeS002G036082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P04LogP6 := by
  have hBridge1 : q11EdgeS002G036082P04LogP6 = N3.frac (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721) (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625) := rfl
  have hBridge2 : q11EdgeS002G036082P04LogP5 = N3.frac (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649) (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625) := rfl
  have hBridge3 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hInt4 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge8 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge10 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge9.trans hBridge8
  have hInt11 : (439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28150013102297794719119783858162038566134455072891499115540996632409531800116564759094683478325497166035646649 : Int) * (7760607520094455399129 : Int) * (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 : Int) = (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721 : Int) * 439781155725754824245133761740820882102883893848352412262250362775067070769517326251995816299284462170282129384765625 * 213131343827730357355225 := rfl
  have hBridge15 : (q11EdgeS002G036082P04LogP5 * (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721) (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721 : Int) * 93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 = (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721 : Int) * 93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 := rfl
  have hBridge19 : (q11EdgeS002G036082P04LogP5 * (q11EdgeS002G036082P04LogY ^ 2)) = q11EdgeS002G036082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04LogY ^ 2) 5 q11EdgeS002G036082P04LogP5 q11EdgeS002G036082P04LogP6 q11EdgeS002G036082P04LogP5_exact hBridge19
def q11EdgeS002G036082P04LogPositive : QI := ⟨((549710758697 : Rat) / 549755813888), ((1099421519427 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P04LogPositive_exact : logPos q11EdgeS002G036082P04LogArgument q11EdgeS002G036082P04LogK = q11EdgeS002G036082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P04LogArgument q11EdgeS002G036082P04LogK q11EdgeS002G036082P04LogDown q11EdgeS002G036082P04LogUp q11EdgeS002G036082P04LogY q11EdgeS002G036082P04LogH0 q11EdgeS002G036082P04LogP6 q11EdgeS002G036082P04LogPositive
    q11EdgeS002G036082P04LogDown_exact q11EdgeS002G036082P04LogUp_exact q11EdgeS002G036082P04LogY_exact q11EdgeS002G036082P04LogH0_exact q11EdgeS002G036082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04LogDown = N3.frac (186783596571) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082P04LogUp = N3.frac (747134386285) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P04LogY = N3.frac (-88094310373) (461661503515) := rfl
  have hBridge7 : q11EdgeS002G036082P04LogH0 = N3.frac (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212) (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125) := rfl
  have hBridge8 : q11EdgeS002G036082P04LogP6 = N3.frac (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721) (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (186783596571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186783596570 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461661503515 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461661503514 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88094310373 : Int) * 1 < (0 : Int) * 461661503515 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88094310372 rfl
  have hBridge16 : q11EdgeS002G036082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082P04LogY) = N3.frac (88094310373) (461661503515) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88094310373) (461661503515))
  have hInt18 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88094310373 : Int) * (308550427856875961795019668191721513540358312344294084937247274261402734720796313892590703948831759864677455582497197212 : Int) * (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) = (-27181537157345576200533352855320990683005647229288720354049885607032266846844813973768217258722941764278700251620429597596518280076 : Int) * 461661503515 * 304768340917948093201877696886388871297298538436908221697739501403121480043275507092633100695404132284005515663642578125 := rfl
  have hBridge22 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0) = N3.frac (-27181537157345576200533352855320990683005647229288720354049885607032266846844813973768217258722941764278700251620429597596518280076) (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27181537157345576200533352855320990683005647229288720354049885607032266846844813973768217258722941764278700251620429597596518280076 : Int) * (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) = (-54363074314691152401066705710641981366011294458577440708099771214064533693689627947536434517445883528557400503240859195193036560152 : Int) * 1 * 140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) = N3.frac (-54363074314691152401066705710641981366011294458577440708099771214064533693689627947536434517445883528557400503240859195193036560152) (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43272063039620097284437913547526044482325461981110059066913799007046067399650877731107367085100828003166866336134967886001828992948490226986600341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88094310373 : Int) * (218461203372449715699681400097637897506755976246904436996729692670841663531340436569161216966957274375122084827687455866872906368721 : Int) * (43272063039620097284437913547526044482325461981110059066913799007046067399650877731107367085100828003166866336134967886001828992948490226986600341796875 : Int) = (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * 461661503515 * 93731148709942478567067215664041254085992559199426881992386865276411907757226933509627066148599548567163285486348806217295085553281494140625 := rfl
  have hBridge32 : ((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) = N3.frac (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933) (43272063039620097284437913547526044482325461981110059066913799007046067399650877731107367085100828003166866336134967886001828992948490226986600341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (461661503515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88094310373 : Int) * (-88094310373 : Int) * (213131343827730357355225 : Int) = (7760607520094455399129 : Int) * 461661503515 * 461661503515 := rfl
  have hBridge37 : (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) = N3.frac (7760607520094455399129) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082P04LogY ^ 2) = (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogY) := pow_two q11EdgeS002G036082P04LogY
  have hBridge39 : (q11EdgeS002G036082P04LogY ^ 2) = N3.frac (7760607520094455399129) (213131343827730357355225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 213131343827730357355225 - (7760607520094455399129 : Int) * 1) * (213131343827730357355225 : Int) = (205370736307635901956096 : Int) * 1 * 213131343827730357355225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2)) = N3.frac (205370736307635901956096) (213131343827730357355225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (43272063039620097284437913547526044482325461981110059066913799007046067399650877731107367085100828003166866336134967886001828992948490226986600341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (213131343827730357355225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41696426665334805018601503939888144330258886612575062865265915292532986370490199410091244439362405883052050347810215156771894937081174451814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205370736307635901956096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * 213131343827730357355225 * (41696426665334805018601503939888144330258886612575062865265915292532986370490199410091244439362405883052050347810215156771894937081174451814400000000000 : Int) = (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * 43272063039620097284437913547526044482325461981110059066913799007046067399650877731107367085100828003166866336134967886001828992948490226986600341796875 * (205370736307635901956096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))) = N3.frac (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933) (41696426665334805018601503939888144330258886612575062865265915292532986370490199410091244439362405883052050347810215156771894937081174451814400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41696426665334805018601503939888144330258886612575062865265915292532986370490199410091244439362405883052050347810215156771894937081174451814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * (20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 : Int) = (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * 1 * 41696426665334805018601503939888144330258886612575062865265915292532986370490199410091244439362405883052050347810215156771894937081174451814400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2)))) = N3.frac (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933) (20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G036082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G036082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747134386285 : Int) * 274877906944 - (186783596571 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G036082P04LogUp - q11EdgeS002G036082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747134386284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (186783596571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (747134386284 : Int) = (1 : Int) * 1099511627776 * (186783596571 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082P04LogUp - q11EdgeS002G036082P04LogDown) / q11EdgeS002G036082P04LogDown) = N3.frac (1) (747134386284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (87562495997203090539063158273765103093543661886407632017058422114319271378029418761191613322661052354409305730401451829220979367870466348810240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-54363074314691152401066705710641981366011294458577440708099771214064533693689627947536434517445883528557400503240859195193036560152 : Int) * 20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 - (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * 140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375) * (87562495997203090539063158273765103093543661886407632017058422114319271378029418761191613322661052354409305730401451829220979367870466348810240000000000 : Int) = (-33832074626147524274342196392562070032790199291119068214514428228066138891775827167074606023646729270113173953223711773215270892177725241025029842680581 : Int) * 140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 * 20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) = N3.frac (-33832074626147524274342196392562070032790199291119068214514428228066138891775827167074606023646729270113173953223711773215270892177725241025029842680581) (87562495997203090539063158273765103093543661886407632017058422114319271378029418761191613322661052354409305730401451829220979367870466348810240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (87562495997203090539063158273765103093543661886407632017058422114319271378029418761191613322661052354409305730401451829220979367870466348810240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33832074626147524274342196392562070032790199291119068214514428228066138891775827167074606023646729270113173953223711773215270892177725241025029842680581 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 87562495997203090539063158273765103093543661886407632017058422114319271378029418761191613322661052354409305730401451829220979367870466348810240000000000) * (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 : Int) = (4275162100603423522631242021636455044942637699528184180256669383412014172110956225187346881483757485724359987751787671698878918723427311392597718539408748693167 : Int) * 87562495997203090539063158273765103093543661886407632017058422114319271378029418761191613322661052354409305730401451829220979367870466348810240000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogK : Rat) * L2.lo)) = N3.frac (4275162100603423522631242021636455044942637699528184180256669383412014172110956225187346881483757485724359987751787671698878918723427311392597718539408748693167) (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-54363074314691152401066705710641981366011294458577440708099771214064533693689627947536434517445883528557400503240859195193036560152 : Int) * 20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 + (19245189054351659572183344117416505447127323835867415153260729532130028834269539631849007527761527814232124570577132960975041582590676153042933 : Int) * 140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375) * (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 : Int) = (-169160372322439681088941279931109897232457767676247739966140704703380054109417924796052365580575330184581701568369326901836770099936879736316750785599719 : Int) * 140699810491952011956306207965715720462074671812595067597043364094571514590970637869759043647296663760777937347830115638758349609375 * 20848213332667402509300751969944072165129443306287531432632957646266493185245099705045622219681202941526025173905107578385947468540587225907200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) = N3.frac (-169160372322439681088941279931109897232457767676247739966140704703380054109417924796052365580575330184581701568369326901836770099936879736316750785599719) (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747134386284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-169160372322439681088941279931109897232457767676247739966140704703380054109417924796052365580575330184581701568369326901836770099936879736316750785599719 : Int) * 747134386284 + (1 : Int) * 437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000) * (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 : Int) = (-169160372321853692158404231143179001577500653776982102415842494903408940843885798438426760046954118839257700860817860614876995725893374028079950785599719 : Int) * 437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 * 747134386284 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogUp - q11EdgeS002G036082P04LogDown) / q11EdgeS002G036082P04LogDown)) = N3.frac (-169160372321853692158404231143179001577500653776982102415842494903408940843885798438426760046954118839257700860817860614876995725893374028079950785599719) (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-169160372321853692158404231143179001577500653776982102415842494903408940843885798438426760046954118839257700860817860614876995725893374028079950785599719 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000) * (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 : Int) = (4275162108502680643863491785109144297792647213799188962362773708175547667571541397239001791494107307002876443206155921452232940132599837714252095702317837203793 : Int) * 437812479986015452695315791368825515467718309432038160085292110571596356890147093805958066613305261772046528652007259146104896839352331744051200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogUp - q11EdgeS002G036082P04LogDown) / q11EdgeS002G036082P04LogDown)) + ((q11EdgeS002G036082P04LogK : Rat) * L2.hi)) = N3.frac (4275162108502680643863491785109144297792647213799188962362773708175547667571541397239001791494107307002876443206155921452232940132599837714252095702317837203793) (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099421517394 : Int) * 4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 ≤ (4275162100603423522631242021636455044942637699528184180256669383412014172110956225187346881483757485724359987751787671698878918723427311392597718539408748693167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3864871333402599736446887970807659466118944373115639353171430164140250848939748637570954195063633923145330931594400093299655979296160025337206480239360938606592 rfl
  have hInt115 : (4275162100603423522631242021636455044942637699528184180256669383412014172110956225187346881483757485724359987751787671698878918723427311392597718539408748693167 : Int) * 1099511627776 < ((1099421517394 : Int)+1) * 4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410641166460832418780805304278527208370492242431608303911500603160494823815594075377855049206925273847310949772858296799024653900640089350793519760639061393407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogK : Rat) * L2.lo))) = N3.frac (1099421517394) 1099511627776 := root129_rdn_cert (1099421517394 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099421519427 : Int)-1) * 4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 < (4275162108502680643863491785109144297792647213799188962362773708175547667571541397239001791494107307002876443206155921452232940132599837714252095702317837203793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1348527198139168696221699917011545116783311553671363827482170888392153182087467585693098838419655029131255969367742007975447076538736970986819120062213671354367 rfl
  have hInt119 : (4275162108502680643863491785109144297792647213799188962362773708175547667571541397239001791494107307002876443206155921452232940132599837714252095702317837203793 : Int) * 1099511627776 ≤ (1099421519427 : Int) * 4275512499863432155227693275086186674489436615547247657082930767300745672755342712948809244270559196992641881367258390098680633196800114688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2926985301724263459005993358074641557706125061875883829600759878908592490667875127255710405850904167861385911999516382123233556658063143701180879937786328645632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogUp - q11EdgeS002G036082P04LogDown) / q11EdgeS002G036082P04LogDown)) + ((q11EdgeS002G036082P04LogK : Rat) * L2.hi))) = N3.frac (1099421519427) 1099511627776 := root129_rup_cert (1099421519427 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082P04LogPositive.lo = N3.frac (549710758697) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G036082P04LogPositive.hi = N3.frac (1099421519427) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099421517394 : Int) * 549755813888 = (549710758697 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogK : Rat) * L2.lo))) = q11EdgeS002G036082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099421519427 : Int) * 1099511627776 = (1099421519427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082P04LogY * q11EdgeS002G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P04LogY) * q11EdgeS002G036082P04LogP6) / ((1 : Rat) - (q11EdgeS002G036082P04LogY ^ 2))))) + ((q11EdgeS002G036082P04LogUp - q11EdgeS002G036082P04LogDown) / q11EdgeS002G036082P04LogDown)) + ((q11EdgeS002G036082P04LogK : Rat) * L2.hi))) = q11EdgeS002G036082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082P04LogValue : QI := ⟨((549710758697 : Rat) / 549755813888), ((1099421519427 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P04LogValue_exact : logI q11EdgeS002G036082P04LogArgument = q11EdgeS002G036082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P04LogArgument q11EdgeS002G036082P04LogK q11EdgeS002G036082P04LogPositive q11EdgeS002G036082P04LogValue q11EdgeS002G036082P04LogK_exact q11EdgeS002G036082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04LogArgument = N3.frac (69046733759599804209088480237836996643795801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (69046733759599804209088480237836996643795801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69046733759599804209088480237836996643795800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P04LogPositive.lo = N3.frac (549710758697) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G036082P04LogPositive.hi = N3.frac (1099421519427) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082P04LogValue.lo = N3.frac (549710758697) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G036082P04LogValue.hi = N3.frac (1099421519427) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549710758697 : Int) * 549755813888 = (549710758697 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G036082P04LogPositive.lo = q11EdgeS002G036082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1099421519427 : Int) * 1099511627776 = (1099421519427 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082P04LogPositive.hi = q11EdgeS002G036082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P04AtanMagnitude : Rat := ((8245870937193133307099 : Rat) / 1025839288950000000000)
def q11EdgeS002G036082P04AtanReduced : Rat := ((1025839288950000000000 : Rat) / 8245870937193133307099)
def q11EdgeS002G036082P04AtanRatio : Rat := ((1025839288950000000000 : Rat) / 8245870937193133307099)
def q11EdgeS002G036082P04AtanDown : Rat := ((68393153071 : Rat) / 549755813888)
def q11EdgeS002G036082P04AtanUp : Rat := ((136786306143 : Rat) / 1099511627776)
def q11EdgeS002G036082P04AtanIndex : Nat := 0
theorem q11EdgeS002G036082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P04AtanArgument = q11EdgeS002G036082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P04AtanArgument = N3.frac (8245870937193133307099) (1025839288950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (0 : Int) * 1025839288950000000000 ≤ (8245870937193133307099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245870937193133307099 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P04AtanMagnitude = N3.frac (8245870937193133307099) (1025839288950000000000) := rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8245870937193133307099 : Int) * 1025839288950000000000 = (8245870937193133307099 : Int) * 1025839288950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P04AtanArgument = q11EdgeS002G036082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P04AtanMagnitude = q11EdgeS002G036082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P04AtanMagnitude = N3.frac (8245870937193133307099) (1025839288950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (1 : Int) * 1025839288950000000000 < (8245870937193133307099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7220031648243133307098 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1025839288950000000000 * (8245870937193133307099 : Int) = (1025839288950000000000 : Int) * 1 * (8245870937193133307099 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P04AtanMagnitude) = N3.frac (1025839288950000000000) (8245870937193133307099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P04AtanReduced = N3.frac (1025839288950000000000) (8245870937193133307099) := rfl
  have hInt14 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025839288950000000000 : Int) * 8245870937193133307099 = (1025839288950000000000 : Int) * 8245870937193133307099 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P04AtanMagnitude) = q11EdgeS002G036082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P04AtanIndex_exact : atIdx q11EdgeS002G036082P04AtanReduced = q11EdgeS002G036082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P04AtanReduced = N3.frac (1025839288950000000000) (8245870937193133307099) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8245870937193133307099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8245870937193133307098 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1025839288950000000000 : Int) * 8 < (1 : Int) * 8245870937193133307099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39156625593133307098 rfl
  have hBridge13 : q11EdgeS002G036082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082P04AtanIndex]
theorem q11EdgeS002G036082P04AtanRatio_exact : (q11EdgeS002G036082P04AtanReduced - (q11EdgeS002G036082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P04AtanReduced * ((q11EdgeS002G036082P04AtanIndex : Rat) / 4)) = q11EdgeS002G036082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P04AtanReduced = N3.frac (1025839288950000000000) (8245870937193133307099) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1025839288950000000000 : Int) * 1 - (0 : Int) * 8245870937193133307099) * (8245870937193133307099 : Int) = (1025839288950000000000 : Int) * 8245870937193133307099 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082P04AtanReduced - ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1025839288950000000000) (8245870937193133307099) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025839288950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8245870937193133307099 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082P04AtanReduced * ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P04AtanReduced * ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1025839288950000000000 : Int) * 1 * (8245870937193133307099 : Int) = (1025839288950000000000 : Int) * 8245870937193133307099 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P04AtanReduced - ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P04AtanReduced * ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1025839288950000000000) (8245870937193133307099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P04AtanRatio = N3.frac (1025839288950000000000) (8245870937193133307099) := rfl
  have hInt35 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8245870937193133307099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1025839288950000000000 : Int) * 8245870937193133307099 = (1025839288950000000000 : Int) * 8245870937193133307099 := rfl
  have hBridge38 : ((q11EdgeS002G036082P04AtanReduced - ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P04AtanReduced * ((q11EdgeS002G036082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P04AtanDown_exact : rdn q11EdgeS002G036082P04AtanRatio = q11EdgeS002G036082P04AtanDown := by
  have hBridge1 : q11EdgeS002G036082P04AtanRatio = N3.frac (1025839288950000000000) (8245870937193133307099) := rfl
  have hInt2 : 0 < (8245870937193133307099 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136786306142 : Int) * 8245870937193133307099 ≤ (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7668523150139284097942 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 < ((136786306142 : Int)+1) * 8245870937193133307099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577347787053849209156 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P04AtanRatio) = N3.frac (136786306142) 1099511627776 := root129_rdn_cert (136786306142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136786306142 : Int) * 549755813888 = (68393153071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P04AtanRatio) = q11EdgeS002G036082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P04AtanUp_exact : rup q11EdgeS002G036082P04AtanRatio = q11EdgeS002G036082P04AtanUp := by
  have hBridge1 : q11EdgeS002G036082P04AtanRatio = N3.frac (1025839288950000000000) (8245870937193133307099) := rfl
  have hInt2 : 0 < (8245870937193133307099 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136786306143 : Int)-1) * 8245870937193133307099 < (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7668523150139284097941 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 ≤ (136786306143 : Int) * 8245870937193133307099 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577347787053849209157 rfl
  have hBridge5 : (rup q11EdgeS002G036082P04AtanRatio) = N3.frac (136786306143) 1099511627776 := root129_rup_cert (136786306143 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P04AtanUp = N3.frac (136786306143) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136786306143 : Int) * 1099511627776 = (136786306143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P04AtanRatio) = q11EdgeS002G036082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P04AtanH0 : Rat := ((8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G036082P04AtanH1 : Rat := ((9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G036082P04AtanH2 : Rat := ((18922654880696093295107633795023433435504071491367023399011938187728250917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G036082P04AtanH3 : Rat := ((8935563012125486097466569700651277643673441084159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G036082P04AtanH4 : Rat := ((3282447393457291099862615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G036082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P04AtanP1 : Rat := ((4677623386993236731041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G036082P04AtanP2 : Rat := ((21880160550546079718889666653541011772943681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G036082P04AtanP3 : Rat := ((102347150702401156703575245759775557104339944747110143446237501921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G036082P04AtanP4 : Rat := ((478741425717672926345107751290299744558246638351199493376553411004003051044915997829761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G036082P04AtanP5 : Rat := ((2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G036082P04AtanP6 : Rat := ((10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G036082P04AtanH6_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 6 0 = q11EdgeS002G036082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P04AtanH5_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 5 1 = q11EdgeS002G036082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4677623386993236731041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH6)) = q11EdgeS002G036082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P04AtanDown ^ 2) 5 0 q11EdgeS002G036082P04AtanH6 q11EdgeS002G036082P04AtanH5 q11EdgeS002G036082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70910e7bf9b8fd8f : q11EdgeS002G036082P04AtanH4 = N3.frac (3282447393457291099862615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanH4_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 4 2 = q11EdgeS002G036082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH4 = N3.frac (3282447393457291099862615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_70910e7bf9b8fd8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4677623386993236731041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4677623386993236731041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH5) = N3.frac (-4677623386993236731041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4677623386993236731041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3282447393457291099862615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH5)) = N3.frac (3282447393457291099862615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3282447393457291099862615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3282447393457291099862615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH5)) = q11EdgeS002G036082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P04AtanDown ^ 2) 4 1 q11EdgeS002G036082P04AtanH5 q11EdgeS002G036082P04AtanH4 q11EdgeS002G036082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c75dd694b0aaf66 : q11EdgeS002G036082P04AtanH3 = N3.frac (8935563012125486097466569700651277643673441084159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanH3_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 3 3 = q11EdgeS002G036082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH3 = N3.frac (8935563012125486097466569700651277643673441084159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c75dd694b0aaf66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P04AtanH4 = N3.frac (3282447393457291099862615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_70910e7bf9b8fd8f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4677623386993236731041 : Int) * (3282447393457291099862615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-15354052694210815559818600254389077206805932215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH4) = N3.frac (-15354052694210815559818600254389077206805932215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-15354052694210815559818600254389077206805932215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8935563012125486097466569700651277643673441084159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH4)) = N3.frac (8935563012125486097466569700651277643673441084159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8935563012125486097466569700651277643673441084159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8935563012125486097466569700651277643673441084159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH4)) = q11EdgeS002G036082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P04AtanDown ^ 2) 3 2 q11EdgeS002G036082P04AtanH4 q11EdgeS002G036082P04AtanH3 q11EdgeS002G036082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08040e5203d5725b : q11EdgeS002G036082P04AtanH2 = N3.frac (18922654880696093295107633795023433435504071491367023399011938187728250917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanH2_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 2 4 = q11EdgeS002G036082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH2 = N3.frac (18922654880696093295107633795023433435504071491367023399011938187728250917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_08040e5203d5725b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P04AtanH3 = N3.frac (8935563012125486097466569700651277643673441084159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c75dd694b0aaf66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4677623386993236731041 : Int) * (8935563012125486097466569700651277643673441084159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-41797198521469904732301891041696223738080515897857626379715792128679519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH3) = N3.frac (-41797198521469904732301891041696223738080515897857626379715792128679519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-41797198521469904732301891041696223738080515897857626379715792128679519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18922654880696093295107633795023433435504071491367023399011938187728250917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH3)) = N3.frac (18922654880696093295107633795023433435504071491367023399011938187728250917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18922654880696093295107633795023433435504071491367023399011938187728250917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18922654880696093295107633795023433435504071491367023399011938187728250917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH3)) = q11EdgeS002G036082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P04AtanDown ^ 2) 2 3 q11EdgeS002G036082P04AtanH3 q11EdgeS002G036082P04AtanH2 q11EdgeS002G036082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32ef657d252b1f22 : q11EdgeS002G036082P04AtanH1 = N3.frac (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanH1_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 1 5 = q11EdgeS002G036082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH1 = N3.frac (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_32ef657d252b1f22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P04AtanH2 = N3.frac (18922654880696093295107633795023433435504071491367023399011938187728250917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_08040e5203d5725b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4677623386993236731041 : Int) * (18922654880696093295107633795023433435504071491367023399011938187728250917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-88513053013945761832352878785737806964741779585706409836558795333285298777147906684845690614597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH2) = N3.frac (-88513053013945761832352878785737806964741779585706409836558795333285298777147906684845690614597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-88513053013945761832352878785737806964741779585706409836558795333285298777147906684845690614597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH2)) = N3.frac (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH2)) = q11EdgeS002G036082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P04AtanDown ^ 2) 1 4 q11EdgeS002G036082P04AtanH2 q11EdgeS002G036082P04AtanH1 q11EdgeS002G036082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41fe2269bbbc4eb6 : q11EdgeS002G036082P04AtanH0 = N3.frac (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanH0_exact : hsum (-q11EdgeS002G036082P04AtanDown ^ 2) 0 6 = q11EdgeS002G036082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge8 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (-4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P04AtanH0 = N3.frac (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_41fe2269bbbc4eb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P04AtanH1 = N3.frac (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_32ef657d252b1f22
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4677623386993236731041 : Int) * (9548459706707347773973311459596421147590429014640598079572945333708370104647226449864065287556283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-44664098433856871911139315547946393695981241998431237470477484351894020725997830110681890591674340037061642182220680603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH1) = N3.frac (-44664098433856871911139315547946393695981241998431237470477484351894020725997830110681890591674340037061642182220680603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-44664098433856871911139315547946393695981241998431237470477484351894020725997830110681890591674340037061642182220680603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH1)) = N3.frac (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P04AtanDown ^ 2)) * q11EdgeS002G036082P04AtanH1)) = q11EdgeS002G036082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P04AtanDown ^ 2) 0 5 q11EdgeS002G036082P04AtanH1 q11EdgeS002G036082P04AtanH0 q11EdgeS002G036082P04AtanH1_exact hBridge33
theorem q11EdgeS002G036082P04AtanP0_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e8b71f3bcab49a9 : q11EdgeS002G036082P04AtanP1 = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanP1_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP1 = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2e8b71f3bcab49a9
  have hBridge2 : q11EdgeS002G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge10 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4677623386993236731041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04AtanP0 * (q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4677623386993236731041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4677623386993236731041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P04AtanP0 * (q11EdgeS002G036082P04AtanDown ^ 2)) = q11EdgeS002G036082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04AtanDown ^ 2) 0 q11EdgeS002G036082P04AtanP0 q11EdgeS002G036082P04AtanP1 q11EdgeS002G036082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b3d7b9cff9ac01c : q11EdgeS002G036082P04AtanP2 = N3.frac (21880160550546079718889666653541011772943681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanP2_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP2 = N3.frac (21880160550546079718889666653541011772943681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b3d7b9cff9ac01c
  have hBridge2 : q11EdgeS002G036082P04AtanP1 = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2e8b71f3bcab49a9
  have hBridge3 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge10 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4677623386993236731041 : Int) * (4677623386993236731041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (21880160550546079718889666653541011772943681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04AtanP1 * (q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (21880160550546079718889666653541011772943681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21880160550546079718889666653541011772943681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (21880160550546079718889666653541011772943681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P04AtanP1 * (q11EdgeS002G036082P04AtanDown ^ 2)) = q11EdgeS002G036082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04AtanDown ^ 2) 1 q11EdgeS002G036082P04AtanP1 q11EdgeS002G036082P04AtanP2 q11EdgeS002G036082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f5cb559d3fcf69f : q11EdgeS002G036082P04AtanP3 = N3.frac (102347150702401156703575245759775557104339944747110143446237501921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanP3_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP3 = N3.frac (102347150702401156703575245759775557104339944747110143446237501921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f5cb559d3fcf69f
  have hBridge2 : q11EdgeS002G036082P04AtanP2 = N3.frac (21880160550546079718889666653541011772943681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b3d7b9cff9ac01c
  have hBridge3 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge10 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21880160550546079718889666653541011772943681 : Int) * (4677623386993236731041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (102347150702401156703575245759775557104339944747110143446237501921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04AtanP2 * (q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (102347150702401156703575245759775557104339944747110143446237501921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102347150702401156703575245759775557104339944747110143446237501921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (102347150702401156703575245759775557104339944747110143446237501921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P04AtanP2 * (q11EdgeS002G036082P04AtanDown ^ 2)) = q11EdgeS002G036082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04AtanDown ^ 2) 2 q11EdgeS002G036082P04AtanP2 q11EdgeS002G036082P04AtanP3 q11EdgeS002G036082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_44cc1612388b4fe6 : q11EdgeS002G036082P04AtanP4 = N3.frac (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanP4_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP4 = N3.frac (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_44cc1612388b4fe6
  have hBridge2 : q11EdgeS002G036082P04AtanP3 = N3.frac (102347150702401156703575245759775557104339944747110143446237501921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f5cb559d3fcf69f
  have hBridge3 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge10 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102347150702401156703575245759775557104339944747110143446237501921 : Int) * (4677623386993236731041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04AtanP3 * (q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P04AtanP3 * (q11EdgeS002G036082P04AtanDown ^ 2)) = q11EdgeS002G036082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04AtanDown ^ 2) 3 q11EdgeS002G036082P04AtanP3 q11EdgeS002G036082P04AtanP4 q11EdgeS002G036082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_baac8c2ad191d101 : q11EdgeS002G036082P04AtanP5 = N3.frac (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanP5_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP5 = N3.frac (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_baac8c2ad191d101
  have hBridge2 : q11EdgeS002G036082P04AtanP4 = N3.frac (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_44cc1612388b4fe6
  have hBridge3 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge10 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478741425717672926345107751290299744558246638351199493376553411004003051044915997829761 : Int) * (4677623386993236731041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04AtanP4 * (q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P04AtanP4 * (q11EdgeS002G036082P04AtanDown ^ 2)) = q11EdgeS002G036082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04AtanDown ^ 2) 4 q11EdgeS002G036082P04AtanP4 q11EdgeS002G036082P04AtanP5 q11EdgeS002G036082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d6bef21a57436e7 : q11EdgeS002G036082P04AtanP6 = N3.frac (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanP6_exact : (q11EdgeS002G036082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P04AtanP6 = N3.frac (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d6bef21a57436e7
  have hBridge2 : q11EdgeS002G036082P04AtanP5 = N3.frac (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_baac8c2ad191d101
  have hBridge3 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68393153071 : Int) * (68393153071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4677623386993236731041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P04AtanDown ^ 2) = (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanDown) := pow_two q11EdgeS002G036082P04AtanDown
  have hBridge10 : (q11EdgeS002G036082P04AtanDown ^ 2) = N3.frac (4677623386993236731041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2239372089259472282464660708870020950809968482805525451064091066292977652404004916039057925337622466062311201 : Int) * (4677623386993236731041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P04AtanP5 * (q11EdgeS002G036082P04AtanDown ^ 2)) = N3.frac (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P04AtanP5 * (q11EdgeS002G036082P04AtanDown ^ 2)) = q11EdgeS002G036082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P04AtanDown ^ 2) 5 q11EdgeS002G036082P04AtanP5 q11EdgeS002G036082P04AtanP6 q11EdgeS002G036082P04AtanP5_exact hBridge19
def q11EdgeS002G036082P04AtanSeries : QI := ⟨((2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Rat) / (45045 * 2 ^ 507)), ((2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G036082P04AtanShifted : QI := ⟨((2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Rat) / (45045 * 2 ^ 507)), ((2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G036082P04AtanPositive : QI := ⟨((520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G036082P04AtanValue : QI := ⟨((1591021717179 : Rat) / 1099511627776), ((795510858591 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8dcd4ee673f5e430 : q11EdgeS002G036082P04AtanSeries.lo = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb46fa9dfa337779 : q11EdgeS002G036082P04AtanSeries.hi = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanSeries_exact : atser q11EdgeS002G036082P04AtanRatio = q11EdgeS002G036082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P04AtanRatio q11EdgeS002G036082P04AtanDown q11EdgeS002G036082P04AtanUp q11EdgeS002G036082P04AtanH0 q11EdgeS002G036082P04AtanP6 q11EdgeS002G036082P04AtanSeries
    q11EdgeS002G036082P04AtanDown_exact q11EdgeS002G036082P04AtanUp_exact q11EdgeS002G036082P04AtanH0_exact q11EdgeS002G036082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04AtanDown = N3.frac (68393153071) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G036082P04AtanUp = N3.frac (136786306143) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P04AtanH0 = N3.frac (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_41fe2269bbbc4eb6
  have hBridge7 : q11EdgeS002G036082P04AtanP6 = N3.frac (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d6bef21a57436e7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (68393153071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68393153071 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68393153071 : Int) * (8693124795678582838203860617059901403718501738619986215613736060973637239321223595076545794091604552468216180948218835557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (594550214816150915369630265885726350680687258004216349544380260628362561004522305477087118457248357552959160125910564745055278545547 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanH0) = N3.frac (594550214816150915369630265885726350680687258004216349544380260628362561004522305477087118457248357552959160125910564745055278545547) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68393153071 : Int) * (10474939256900013583996027366645694222901917619241740496973589472072933420125121660771084058831032356531641791450077526694478690241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) = N3.frac (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) / (13 : Rat)) = N3.frac (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((594550214816150915369630265885726350680687258004216349544380260628362561004522305477087118457248357552959160125910564745055278545547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanH0) - ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) / (13 : Rat))) = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((594550214816150915369630265885726350680687258004216349544380260628362561004522305477087118457248357552959160125910564745055278545547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (716414124006589621992219615542904004809991245552232252761974317007798215078608997717614487926238765285222423697585811338032569712200306880111 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2335993093685656909784829290288461197325209338530731651413421093670409800565497490596121826996381886601311482197928896123441752359775086702659322767003728999 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanH0) + ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) / (13 : Rat))) = N3.frac (2335993093685656909784829290288461197325209338530731651413421093670409800565497490596121826996381886601311482197928896123441752359775086702659322767003728999) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((136786306143 : Int) * 549755813888 - (68393153071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G036082P04AtanUp - q11EdgeS002G036082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2335993093685656909784829290288461197325209338530731651413421093670409800565497490596121826996381886601311482197928896123441752359775086702659322767003728999 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanH0) + ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P04AtanUp - q11EdgeS002G036082P04AtanDown)) = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082P04AtanSeries.lo = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dcd4ee673f5e430
  have hBridge52 : q11EdgeS002G036082P04AtanSeries.hi = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb46fa9dfa337779
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanH0) - ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) / (13 : Rat))) = q11EdgeS002G036082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanH0) + ((q11EdgeS002G036082P04AtanDown * q11EdgeS002G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P04AtanUp - q11EdgeS002G036082P04AtanDown)) = q11EdgeS002G036082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7bfa2c009dc5c2f7 : q11EdgeS002G036082P04AtanShifted.lo = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5fba5ce7c6ad615 : q11EdgeS002G036082P04AtanShifted.hi = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanShifted_exact : atanS q11EdgeS002G036082P04AtanReduced = q11EdgeS002G036082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P04AtanReduced q11EdgeS002G036082P04AtanRatio q11EdgeS002G036082P04AtanIndex q11EdgeS002G036082P04AtanSeries q11EdgeS002G036082P04AtanShifted
    q11EdgeS002G036082P04AtanIndex_exact q11EdgeS002G036082P04AtanRatio_exact q11EdgeS002G036082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04AtanSeries.lo = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dcd4ee673f5e430
  have hBridge5 : q11EdgeS002G036082P04AtanSeries.hi = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb46fa9dfa337779
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082P04AtanSeries.lo) = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082P04AtanSeries.hi) = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082P04AtanShifted.lo = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bfa2c009dc5c2f7
  have hBridge17 : q11EdgeS002G036082P04AtanShifted.hi = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5fba5ce7c6ad615
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082P04AtanSeries.lo) = q11EdgeS002G036082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082P04AtanSeries.hi) = q11EdgeS002G036082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1569900ebc41c31b : q11EdgeS002G036082P04AtanPositive.lo = N3.frac (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe197d61daf46edc : q11EdgeS002G036082P04AtanPositive.hi = N3.frac (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P04AtanPositive_exact : atanP q11EdgeS002G036082P04AtanMagnitude = q11EdgeS002G036082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P04AtanMagnitude q11EdgeS002G036082P04AtanReduced q11EdgeS002G036082P04AtanShifted q11EdgeS002G036082P04AtanPositive
    q11EdgeS002G036082P04AtanReduced_exact q11EdgeS002G036082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04AtanMagnitude = N3.frac (8245870937193133307099) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (1 : Int) * 1025839288950000000000 < (8245870937193133307099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7220031648243133307098 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P04AtanShifted.lo = N3.frac (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bfa2c009dc5c2f7
  have hBridge24 : q11EdgeS002G036082P04AtanShifted.hi = N3.frac (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5fba5ce7c6ad615
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2335993093702822335010535329114460226526385263365014561976939602641412086362168006950508587538168896905571125244913076312939281818799189982014003041859910759 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P04AtanShifted.hi) = N3.frac (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2335993093680692159905463624208055115389497013777398412081744124158769318548633448965627066642198818199982647554502304727217482687202520994553774640324559769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P04AtanShifted.lo) = N3.frac (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P04AtanPositive.lo = N3.frac (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1569900ebc41c31b
  have hBridge46 : q11EdgeS002G036082P04AtanPositive.hi = N3.frac (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe197d61daf46edc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P04AtanShifted.hi) = q11EdgeS002G036082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P04AtanShifted.lo) = q11EdgeS002G036082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P04AtanValue_exact : atanI q11EdgeS002G036082P04AtanArgument = q11EdgeS002G036082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P04AtanArgument q11EdgeS002G036082P04AtanMagnitude q11EdgeS002G036082P04AtanPositive q11EdgeS002G036082P04AtanValue
    q11EdgeS002G036082P04AtanMagnitude_exact q11EdgeS002G036082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04AtanArgument = N3.frac (8245870937193133307099) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (0 : Int) * 1025839288950000000000 ≤ (8245870937193133307099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245870937193133307099 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P04AtanPositive.lo = N3.frac (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1569900ebc41c31b
  have hBridge10 : q11EdgeS002G036082P04AtanPositive.hi = N3.frac (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe197d61daf46edc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1591021717179 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336974362576816905102089989475508989031711756530980446204139142270910551901234915347107657600562777354161481737545122319000503517222252728366141636045905742201263275114496 rfl
  have hInt13 : (520907675146610521990868845263543125120988631028515843050373492727270848674664499442834988127092111835429672470709588709490854529755742876798225881400436739819730706351221 : Int) * 1099511627776 < ((1591021717179 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23010695852581802258125171397535942148948988010059235051414714359681115235114121090189464735424411998528192790106106681512658887830011749385771267429294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P04AtanPositive.lo) = N3.frac (1591021717179) 1099511627776 := root129_rdn_cert (1591021717179 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1591021717182 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81107657516571639104165797551596008227650795119161928409057116930134552821321228828111305858719743989794847952933888260663587912825476576691271634339647210190240871350271 rfl
  have hInt17 : (520907675147032621584974367954570221027801766036746427010613258060439051532952128917044799202031098814216280108650106084509799864590285585434905546909572402075128454462347 : Int) * 1099511627776 ≤ (1591021717182 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 278877400912827068256049363321448922953009949421877752846496739700457114315027807609185816477267445362894826574717340739849574492226787901060641269135552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G036082P04AtanPositive.hi) = N3.frac (1591021717182) 1099511627776 := root129_rup_cert (1591021717182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P04AtanValue.lo = N3.frac (1591021717179) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G036082P04AtanValue.hi = N3.frac (795510858591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591021717179 : Int) * 1099511627776 = (1591021717179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P04AtanPositive.lo) = q11EdgeS002G036082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591021717182 : Int) * 549755813888 = (795510858591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P04AtanPositive.hi) = q11EdgeS002G036082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P04 : EV := ⟨⟨((-1124355547 : Rat) / 2147483648), ((-575670038399 : Rat) / 1099511627776)⟩, ⟨((549710758697 : Rat) / 1099511627776), ((1099421519427 : Rat) / 2199023255552)⟩, ⟨((1591021717179 : Rat) / 1099511627776), ((795510858591 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082P04AtU_exact : edge q11EdgeS002G036082P04U q11EdgeS002G036082Y = q11EdgeS002G036082P04 := by
  refine q11Edge082_exact q11EdgeS002G036082P04U q11EdgeS002G036082Y q11EdgeS002G036082P04LogArgument q11EdgeS002G036082P04AtanArgument q11EdgeS002G036082P04LogValue q11EdgeS002G036082P04AtanValue q11EdgeS002G036082P04
    q11EdgeS002G036082P04LogArgument_exact q11EdgeS002G036082P04AtanArgument_exact q11EdgeS002G036082P04LogValue_exact q11EdgeS002G036082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P04U = N3.frac (8245870937193133307099) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (8245870937193133307099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245870937193133307099 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P04LogValue.lo = N3.frac (549710758697) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G036082P04LogValue.hi = N3.frac (1099421519427) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (549710758697 : Int) * (1099511627776 : Int) = (549710758697 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) = N3.frac (549710758697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1099421519427 : Int) * (2199023255552 : Int) = (1099421519427 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) = N3.frac (1099421519427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P04AtanValue.lo = N3.frac (1591021717179) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G036082P04AtanValue.hi = N3.frac (795510858591) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((549710758697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-549800869079 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) - (1 : Rat)) = N3.frac (-549800869079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8245870937193133307099 : Int) * (-549800869079 : Int) * (5541686471091507817175979130880000 : Int) = (-4533587007582052917114131600291821 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4533587007582052917114131600291821) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (1591021717179 : Int) * (8658885111080480964337467392 : Int) = (2550207167273302124800078125 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.lo) = N3.frac (2550207167273302124800078125) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4533587007582052917114131600291821 : Int) * 8658885111080480964337467392 + (2550207167273302124800078125 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-2901454420527139557242081600291821 : Int) * 5541686471091507817175979130880000 * 8658885111080480964337467392 := rfl
  have hBridge57 : ((q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.lo)) = N3.frac (-2901454420527139557242081600291821) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1099421519427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099601736125 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1099601736125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88666983537464125074815666094080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8245870937193133307099 : Int) * (-1099601736125 : Int) * (88666983537464125074815666094080 : Int) = (-72537391987202001751316985498011 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) - (1 : Rat))) = N3.frac (-72537391987202001751316985498011) (88666983537464125074815666094080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (795510858591 : Int) * (4329442555540240482168733696 : Int) = (1275103583639055373233515625 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.hi) = N3.frac (1275103583639055373233515625) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88666983537464125074815666094080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88666983537464125074815666094080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-72537391987202001751316985498011 : Int) * 4329442555540240482168733696 + (1275103583639055373233515625 : Int) * 88666983537464125074815666094080) * (88666983537464125074815666094080 : Int) = (-46423270594274147707494585498011 : Int) * 88666983537464125074815666094080 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.hi)) = N3.frac (-46423270594274147707494585498011) (88666983537464125074815666094080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-575670040064 : Int) * 5541686471091507817175979130880000 ≤ (-2901454420527139557242081600291821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3709040355504023988638395247099904 rfl
  have hInt80 : (-2901454420527139557242081600291821 : Int) * 1099511627776 < ((-575670040064 : Int)+1) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832646115587483828537583883780095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.lo))) = N3.frac (-575670040064) 1099511627776 := root129_rdn_cert (-575670040064 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88666983537464125074815666094080 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-575670038399 : Int)-1) * 88666983537464125074815666094080 < (-46423270594274147707494585498011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28057709379106957676133392318463 rfl
  have hInt84 : (-46423270594274147707494585498011 : Int) * 1099511627776 ≤ (-575670038399 : Int) * 88666983537464125074815666094080 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60609274158357167398682273775616 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.hi))) = N3.frac (-575670038399) 1099511627776 := root129_rup_cert (-575670038399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P04.g.lo = N3.frac (-1124355547) (2147483648) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-575670040064 : Int) * 2147483648 = (-1124355547 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.lo))) = q11EdgeS002G036082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P04.g.hi = N3.frac (-575670038399) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-575670038399 : Int) * 1099511627776 = (-575670038399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P04AtanValue.hi))) = q11EdgeS002G036082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P04.l.lo = N3.frac (549710758697) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (549710758697 : Int) * 1099511627776 = (549710758697 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.lo) = q11EdgeS002G036082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P04.l.hi = N3.frac (1099421519427) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1099421519427 : Int) * 2199023255552 = (1099421519427 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P04LogValue.hi) = q11EdgeS002G036082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P04.a.lo = N3.frac (1591021717179) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591021717179 : Int) * 1099511627776 = (1591021717179 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G036082P04AtanValue.lo = q11EdgeS002G036082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P04.a.hi = N3.frac (795510858591) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (795510858591 : Int) * 549755813888 = (795510858591 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082P04AtanValue.hi = q11EdgeS002G036082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P04_exact : edge (q11EdgeS002G036082X - pinnedEdge 4) q11EdgeS002G036082Y = q11EdgeS002G036082P04 := by
  rw [q11EdgeS002G036082P04U_exact]
  exact q11EdgeS002G036082P04AtU_exact

end Li2Lean.P0.Q11Data
end
