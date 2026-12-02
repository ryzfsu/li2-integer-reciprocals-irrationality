/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082P03U : Rat := ((2220853519046059460199 : Rat) / 1257606399579386661250)
def q11EdgeS002G021082P03LogArgument : Rat := ((4982051253102092977360906904435823265119601 : Rat) / 1581573856263027946702179580734422251562500)
def q11EdgeS002G021082P03AtanArgument : Rat := ((2220853519046059460199 : Rat) / 223295544162500000000)
theorem q11EdgeS002G021082P03U_exact : q11EdgeS002G021082X - pinnedEdge 3 = q11EdgeS002G021082P03U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (20 : Int) * 5030425598317546645000) * (1257606399579386661250 : Int) = (2220853519046059460199 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 3) = N3.frac (2220853519046059460199) (1257606399579386661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P03U = N3.frac (2220853519046059460199) (1257606399579386661250) := rfl
  have hInt9 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2220853519046059460199 : Int) * 1257606399579386661250 = (2220853519046059460199 : Int) * 1257606399579386661250 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 3) = q11EdgeS002G021082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P03LogArgument_exact : q11EdgeS002G021082P03U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P03LogArgument := by
  have hBridge1 : q11EdgeS002G021082P03U = N3.frac (2220853519046059460199) (1257606399579386661250) := rfl
  have hInt2 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220853519046059460199 : Int) * (2220853519046059460199 : Int) * (1581573856263027946702179580734422251562500 : Int) = (4932190353059265989534500654435823265119601 : Int) * 1257606399579386661250 * 1257606399579386661250 := rfl
  have hBridge6 : (q11EdgeS002G021082P03U * q11EdgeS002G021082P03U) = N3.frac (4932190353059265989534500654435823265119601) (1581573856263027946702179580734422251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03U ^ 2) = (q11EdgeS002G021082P03U * q11EdgeS002G021082P03U) := pow_two q11EdgeS002G021082P03U
  have hBridge8 : (q11EdgeS002G021082P03U ^ 2) = N3.frac (4932190353059265989534500654435823265119601) (1581573856263027946702179580734422251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4932190353059265989534500654435823265119601 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 1581573856263027946702179580734422251562500) * (1581573856263027946702179580734422251562500 : Int) = (4982051253102092977360906904435823265119601 : Int) * 1581573856263027946702179580734422251562500 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P03U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (4982051253102092977360906904435823265119601) (1581573856263027946702179580734422251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P03LogArgument = N3.frac (4982051253102092977360906904435823265119601) (1581573856263027946702179580734422251562500) := rfl
  have hInt23 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4982051253102092977360906904435823265119601 : Int) * 1581573856263027946702179580734422251562500 = (4982051253102092977360906904435823265119601 : Int) * 1581573856263027946702179580734422251562500 := rfl
  have hBridge26 : ((q11EdgeS002G021082P03U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P03AtanArgument_exact : q11EdgeS002G021082P03U / q11EdgeS002G021082Y = q11EdgeS002G021082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P03U = N3.frac (2220853519046059460199) (1257606399579386661250) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223295544162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2220853519046059460199 : Int) * 1006085119663509329 * (223295544162500000000 : Int) = (2220853519046059460199 : Int) * 1257606399579386661250 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P03U / q11EdgeS002G021082Y) = N3.frac (2220853519046059460199) (223295544162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P03AtanArgument = N3.frac (2220853519046059460199) (223295544162500000000) := rfl
  have hInt10 : (223295544162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223295544162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2220853519046059460199 : Int) * 223295544162500000000 = (2220853519046059460199 : Int) * 223295544162500000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P03U / q11EdgeS002G021082Y) = q11EdgeS002G021082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P03LogK : Int := 2
def q11EdgeS002G021082P03LogDown : Rat := ((216470418899 : Rat) / 274877906944)
def q11EdgeS002G021082P03LogUp : Rat := ((865881675597 : Rat) / 1099511627776)
def q11EdgeS002G021082P03LogY : Rat := ((-58407488045 : Rat) / 491348325843)
theorem q11EdgeS002G021082P03LogK_exact : logRed q11EdgeS002G021082P03LogArgument = q11EdgeS002G021082P03LogK := by
  have hBridge1 : q11EdgeS002G021082P03LogArgument = N3.frac (4982051253102092977360906904435823265119601) (1581573856263027946702179580734422251562500) := rfl
  have hInt2 : (1581573856263027946702179580734422251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (649203691756954163583076535120475224915401 : Int) * 4982051253102092977360906904435823265119601 + (-2045030052329303516470978996040695412508078 : Int) * 1581573856263027946702179580734422251562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P03LogArgument.num = (4982051253102092977360906904435823265119601 : Int) ∧ q11EdgeS002G021082P03LogArgument.den = (1581573856263027946702179580734422251562500 : Nat) := N3.canonical hInt2 (649203691756954163583076535120475224915401) (-2045030052329303516470978996040695412508078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4982051253102092977360906904435823265119601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4982051253102092977360906904435823265119601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4982051253102092977360906904435823265119601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581573856263027946702179580734422251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581573856263027946702179580734422251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581573856263027946702179580734422251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3163147712526055893404359161468844503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4982051253102092977360906904435823265119601 : Int) * 1 * (3163147712526055893404359161468844503125000 : Int) = (4982051253102092977360906904435823265119601 : Int) * 1581573856263027946702179580734422251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P03LogArgument / pow2z (1 : Int)) = N3.frac (4982051253102092977360906904435823265119601) (3163147712526055893404359161468844503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3163147712526055893404359161468844503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163147712526055893404359161468844503124999 rfl
  have hInt41 : (4 : Int) * 3163147712526055893404359161468844503125000 < (4982051253102092977360906904435823265119601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293562909202055358465284067432091782858802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4982051253102092977360906904435823265119601 : Int) - (Nat.log2 1581573856263027946702179580734422251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G021082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G021082P03LogDown_exact : rdn (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK) = q11EdgeS002G021082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogArgument = N3.frac (4982051253102092977360906904435823265119601) (1581573856263027946702179580734422251562500) := rfl
  have hInt10 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4982051253102092977360906904435823265119601 : Int) * 1 * (6326295425052111786808718322937689006250000 : Int) = (4982051253102092977360906904435823265119601 : Int) * 1581573856263027946702179580734422251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK) = N3.frac (4982051253102092977360906904435823265119601) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6326295425052111786808718322937689006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865881675596 : Int) * 6326295425052111786808718322937689006250000 ≤ (4982051253102092977360906904435823265119601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311229470354516117356115326605582358637376 rfl
  have hInt18 : (4982051253102092977360906904435823265119601 : Int) * 1099511627776 < ((865881675596 : Int)+1) * 6326295425052111786808718322937689006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4015065954697595669452602996332106647612623 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK)) = N3.frac (865881675596) 1099511627776 := root129_rdn_cert (865881675596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P03LogDown = N3.frac (216470418899) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865881675596 : Int) * 274877906944 = (216470418899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK)) = q11EdgeS002G021082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P03LogUp_exact : rup (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK) = q11EdgeS002G021082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogArgument = N3.frac (4982051253102092977360906904435823265119601) (1581573856263027946702179580734422251562500) := rfl
  have hInt10 : (1581573856263027946702179580734422251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4982051253102092977360906904435823265119601 : Int) * 1 * (6326295425052111786808718322937689006250000 : Int) = (4982051253102092977360906904435823265119601 : Int) * 1581573856263027946702179580734422251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK) = N3.frac (4982051253102092977360906904435823265119601) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6326295425052111786808718322937689006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865881675597 : Int)-1) * 6326295425052111786808718322937689006250000 < (4982051253102092977360906904435823265119601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2311229470354516117356115326605582358637375 rfl
  have hInt18 : (4982051253102092977360906904435823265119601 : Int) * 1099511627776 ≤ (865881675597 : Int) * 6326295425052111786808718322937689006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4015065954697595669452602996332106647612624 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK)) = N3.frac (865881675597) 1099511627776 := root129_rup_cert (865881675597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P03LogUp = N3.frac (865881675597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865881675597 : Int) * 1099511627776 = (865881675597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P03LogArgument / pow2z q11EdgeS002G021082P03LogK)) = q11EdgeS002G021082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P03LogY_exact : logCoordinate q11EdgeS002G021082P03LogDown = q11EdgeS002G021082P03LogY := by
  have hBridge1 : q11EdgeS002G021082P03LogDown = N3.frac (216470418899) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216470418899 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58407488045 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P03LogDown - (1 : Rat)) = N3.frac (-58407488045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216470418899 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491348325843 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P03LogDown + (1 : Rat)) = N3.frac (491348325843) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58407488045 : Int) * 274877906944 * (491348325843 : Int) = (-58407488045 : Int) * 274877906944 * (491348325843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P03LogDown - (1 : Rat)) / (q11EdgeS002G021082P03LogDown + (1 : Rat))) = N3.frac (-58407488045) (491348325843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P03LogDown = ((q11EdgeS002G021082P03LogDown - (1 : Rat)) / (q11EdgeS002G021082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P03LogDown = N3.frac (-58407488045) (491348325843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt23 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58407488045 : Int) * 491348325843 = (-58407488045 : Int) * 491348325843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P03LogDown = q11EdgeS002G021082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P03LogH0 : Rat := ((63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148 : Rat) / 63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173)
def q11EdgeS002G021082P03LogH1 : Rat := ((87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399 : Rat) / 261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877)
def q11EdgeS002G021082P03LogH2 : Rat := ((1094554299431450079125961907969398843324166892167910191742928252460036448 : Rat) / 5417483699985017366175712746976986042385197845781540000101767385420687865)
def q11EdgeS002G021082P03LogH3 : Rat := ((648264471542425911090789257140452274578783801511 : Rat) / 4487956591721458638323793187805367027526542792477)
def q11EdgeS002G021082P03LogH4 : Rat := ((298484206925938808840596 : Rat) / 2655654950395907918267139)
def q11EdgeS002G021082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P03LogP1 : Rat := ((3411434659726817922025 : Rat) / 241423177308718901660649)
def q11EdgeS002G021082P03LogP2 : Rat := ((11637886437585429981485153220726738980100625 : Rat) / 58285150541837125173036275166303467889955101201)
def q11EdgeS002G021082P03LogP3 : Rat := ((39701889159143600549584952068671847812038928018433179087903765625 : Rat) / 14071386233727317834222630511628535175026487911120883117147447754339449)
def q11EdgeS002G021082P03LogP4 : Rat := ((135440400734134890252021179831946872562324214027652314456795067830722696619735125390625 : Rat) / 3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401)
def q11EdgeS002G021082P03LogP5 : Rat := ((462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625 : Rat) / 820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249)
def q11EdgeS002G021082P03LogP6 : Rat := ((1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625 : Rat) / 198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601)
theorem q11EdgeS002G021082P03LogH6_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 6 0 = q11EdgeS002G021082P03LogH6 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P03LogH5_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 5 1 = q11EdgeS002G021082P03LogH5 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3411434659726817922025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241423177308718901660649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH6)) = q11EdgeS002G021082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 5 0 q11EdgeS002G021082P03LogH6 q11EdgeS002G021082P03LogH5 q11EdgeS002G021082P03LogH6_exact hBridge32
theorem q11EdgeS002G021082P03LogH4_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 4 2 = q11EdgeS002G021082P03LogH4 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH4 = N3.frac (298484206925938808840596) (2655654950395907918267139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2655654950395907918267139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3411434659726817922025 : Int) * (1 : Int) * (2655654950395907918267139 : Int) = (3411434659726817922025 : Int) * 241423177308718901660649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH5) = N3.frac (3411434659726817922025) (2655654950395907918267139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2655654950395907918267139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2655654950395907918267139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2655654950395907918267139 + (3411434659726817922025 : Int) * 9) * (2655654950395907918267139 : Int) = (298484206925938808840596 : Int) * 9 * 2655654950395907918267139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH5)) = N3.frac (298484206925938808840596) (2655654950395907918267139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2655654950395907918267139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2655654950395907918267139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298484206925938808840596 : Int) * 2655654950395907918267139 = (298484206925938808840596 : Int) * 2655654950395907918267139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH5)) = q11EdgeS002G021082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 4 1 q11EdgeS002G021082P03LogH5 q11EdgeS002G021082P03LogH4 q11EdgeS002G021082P03LogH5_exact hBridge32
theorem q11EdgeS002G021082P03LogH3_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 3 3 = q11EdgeS002G021082P03LogH3 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH3 = N3.frac (648264471542425911090789257140452274578783801511) (4487956591721458638323793187805367027526542792477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P03LogH4 = N3.frac (298484206925938808840596) (2655654950395907918267139) := rfl
  have hInt19 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2655654950395907918267139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641136655960208376903399026829338146789506113211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3411434659726817922025 : Int) * (298484206925938808840596 : Int) * (641136655960208376903399026829338146789506113211 : Int) = (1018259368888219169627175758730589684182526900 : Int) * 241423177308718901660649 * 2655654950395907918267139 := rfl
  have hBridge23 : ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH4) = N3.frac (1018259368888219169627175758730589684182526900) (641136655960208376903399026829338146789506113211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641136655960208376903399026829338146789506113211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4487956591721458638323793187805367027526542792477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 641136655960208376903399026829338146789506113211 + (1018259368888219169627175758730589684182526900 : Int) * 7) * (4487956591721458638323793187805367027526542792477 : Int) = (648264471542425911090789257140452274578783801511 : Int) * 7 * 641136655960208376903399026829338146789506113211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH4)) = N3.frac (648264471542425911090789257140452274578783801511) (4487956591721458638323793187805367027526542792477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4487956591721458638323793187805367027526542792477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4487956591721458638323793187805367027526542792477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648264471542425911090789257140452274578783801511 : Int) * 4487956591721458638323793187805367027526542792477 = (648264471542425911090789257140452274578783801511 : Int) * 4487956591721458638323793187805367027526542792477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH4)) = q11EdgeS002G021082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 3 2 q11EdgeS002G021082P03LogH4 q11EdgeS002G021082P03LogH3 q11EdgeS002G021082P03LogH4_exact hBridge32
theorem q11EdgeS002G021082P03LogH2_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 2 4 = q11EdgeS002G021082P03LogH2 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH2 = N3.frac (1094554299431450079125961907969398843324166892167910191742928252460036448) (5417483699985017366175712746976986042385197845781540000101767385420687865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P03LogH3 = N3.frac (648264471542425911090789257140452274578783801511) (4487956591721458638323793187805367027526542792477) := rfl
  have hInt19 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4487956591721458638323793187805367027526542792477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1083496739997003473235142549395397208477039569156308000020353477084137573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3411434659726817922025 : Int) * (648264471542425911090789257140452274578783801511 : Int) * (1083496739997003473235142549395397208477039569156308000020353477084137573 : Int) = (2211511886889321178163871714800326969425464602320438344514955075179775 : Int) * 241423177308718901660649 * 4487956591721458638323793187805367027526542792477 := rfl
  have hBridge23 : ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH3) = N3.frac (2211511886889321178163871714800326969425464602320438344514955075179775) (1083496739997003473235142549395397208477039569156308000020353477084137573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1083496739997003473235142549395397208477039569156308000020353477084137573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5417483699985017366175712746976986042385197845781540000101767385420687865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1083496739997003473235142549395397208477039569156308000020353477084137573 + (2211511886889321178163871714800326969425464602320438344514955075179775 : Int) * 5) * (5417483699985017366175712746976986042385197845781540000101767385420687865 : Int) = (1094554299431450079125961907969398843324166892167910191742928252460036448 : Int) * 5 * 1083496739997003473235142549395397208477039569156308000020353477084137573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH3)) = N3.frac (1094554299431450079125961907969398843324166892167910191742928252460036448) (5417483699985017366175712746976986042385197845781540000101767385420687865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5417483699985017366175712746976986042385197845781540000101767385420687865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5417483699985017366175712746976986042385197845781540000101767385420687865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1094554299431450079125961907969398843324166892167910191742928252460036448 : Int) * 5417483699985017366175712746976986042385197845781540000101767385420687865 = (1094554299431450079125961907969398843324166892167910191742928252460036448 : Int) * 5417483699985017366175712746976986042385197845781540000101767385420687865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH3)) = q11EdgeS002G021082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 2 3 q11EdgeS002G021082P03LogH3 q11EdgeS002G021082P03LogH2 q11EdgeS002G021082P03LogH3_exact hBridge32
theorem q11EdgeS002G021082P03LogH1_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 1 5 = q11EdgeS002G021082P03LogH1 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH1 = N3.frac (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399) (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P03LogH2 = N3.frac (1094554299431450079125961907969398843324166892167910191742928252460036448) (5417483699985017366175712746976986042385197845781540000101767385420687865) := rfl
  have hInt19 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5417483699985017366175712746976986042385197845781540000101767385420687865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3411434659726817922025 : Int) * (1094554299431450079125961907969398843324166892167910191742928252460036448 : Int) * (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) = (746800094806690895202979013000685797538039292567046799948188758308376955310423903498224393440 : Int) * 241423177308718901660649 * 5417483699985017366175712746976986042385197845781540000101767385420687865 := rfl
  have hBridge23 : ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH2) = N3.frac (746800094806690895202979013000685797538039292567046799948188758308376955310423903498224393440) (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 + (746800094806690895202979013000685797538039292567046799948188758308376955310423903498224393440 : Int) * 3) * (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) = (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399 : Int) * 3 * 261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH2)) = N3.frac (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399) (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399 : Int) * 261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 = (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399 : Int) * 261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH2)) = q11EdgeS002G021082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 1 4 q11EdgeS002G021082P03LogH2 q11EdgeS002G021082P03LogH1 q11EdgeS002G021082P03LogH2_exact hBridge32
theorem q11EdgeS002G021082P03LogH0_exact : hsum (q11EdgeS002G021082P03LogY ^ 2) 0 6 = q11EdgeS002G021082P03LogH0 := by
  have hBridge1 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt2 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge6 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge8 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P03LogH0 = N3.frac (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148) (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P03LogH1 = N3.frac (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399) (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877) := rfl
  have hInt19 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3411434659726817922025 : Int) * (87940541952711848399613404231511583552360424331049179087290328227637182342350277687340116548399 : Int) * (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) = (300003412812641500634217210863759712367380284005131830768020627143553967970087998866559490097702065720069676520587975 : Int) * 241423177308718901660649 * 261581225573715472513231275655532693264467155115446396862026418407986416161119561351525676464877 := rfl
  have hBridge23 : ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH1) = N3.frac (300003412812641500634217210863759712367380284005131830768020627143553967970087998866559490097702065720069676520587975) (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 + (300003412812641500634217210863759712367380284005131830768020627143553967970087998866559490097702065720069676520587975 : Int) * 1) * (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) = (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148 : Int) * 1 * 63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH1)) = N3.frac (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148) (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148 : Int) * 63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 = (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148 : Int) * 63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P03LogY ^ 2) * q11EdgeS002G021082P03LogH1)) = q11EdgeS002G021082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 0 5 q11EdgeS002G021082P03LogH1 q11EdgeS002G021082P03LogH0 q11EdgeS002G021082P03LogH1_exact hBridge32
theorem q11EdgeS002G021082P03LogP0_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P03LogP0 := by
  have hBridge1 : q11EdgeS002G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P03LogP1_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P03LogP1 := by
  have hBridge1 : q11EdgeS002G021082P03LogP1 = N3.frac (3411434659726817922025) (241423177308718901660649) := rfl
  have hBridge2 : q11EdgeS002G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt4 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge8 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge10 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3411434659726817922025 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 1 * 241423177308718901660649 := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogP0 * (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3411434659726817922025 : Int) * 241423177308718901660649 = (3411434659726817922025 : Int) * 241423177308718901660649 := rfl
  have hBridge19 : (q11EdgeS002G021082P03LogP0 * (q11EdgeS002G021082P03LogY ^ 2)) = q11EdgeS002G021082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 0 q11EdgeS002G021082P03LogP0 q11EdgeS002G021082P03LogP1 q11EdgeS002G021082P03LogP0_exact hBridge19
theorem q11EdgeS002G021082P03LogP2_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P03LogP2 := by
  have hBridge1 : q11EdgeS002G021082P03LogP2 = N3.frac (11637886437585429981485153220726738980100625) (58285150541837125173036275166303467889955101201) := rfl
  have hBridge2 : q11EdgeS002G021082P03LogP1 = N3.frac (3411434659726817922025) (241423177308718901660649) := rfl
  have hBridge3 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt4 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge8 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge10 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge9.trans hBridge8
  have hInt11 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58285150541837125173036275166303467889955101201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3411434659726817922025 : Int) * (3411434659726817922025 : Int) * (58285150541837125173036275166303467889955101201 : Int) = (11637886437585429981485153220726738980100625 : Int) * 241423177308718901660649 * 241423177308718901660649 := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogP1 * (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (11637886437585429981485153220726738980100625) (58285150541837125173036275166303467889955101201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58285150541837125173036275166303467889955101201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58285150541837125173036275166303467889955101201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11637886437585429981485153220726738980100625 : Int) * 58285150541837125173036275166303467889955101201 = (11637886437585429981485153220726738980100625 : Int) * 58285150541837125173036275166303467889955101201 := rfl
  have hBridge19 : (q11EdgeS002G021082P03LogP1 * (q11EdgeS002G021082P03LogY ^ 2)) = q11EdgeS002G021082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 1 q11EdgeS002G021082P03LogP1 q11EdgeS002G021082P03LogP2 q11EdgeS002G021082P03LogP1_exact hBridge19
theorem q11EdgeS002G021082P03LogP3_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P03LogP3 := by
  have hBridge1 : q11EdgeS002G021082P03LogP3 = N3.frac (39701889159143600549584952068671847812038928018433179087903765625) (14071386233727317834222630511628535175026487911120883117147447754339449) := rfl
  have hBridge2 : q11EdgeS002G021082P03LogP2 = N3.frac (11637886437585429981485153220726738980100625) (58285150541837125173036275166303467889955101201) := rfl
  have hBridge3 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt4 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge8 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge10 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge9.trans hBridge8
  have hInt11 : (58285150541837125173036275166303467889955101201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14071386233727317834222630511628535175026487911120883117147447754339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11637886437585429981485153220726738980100625 : Int) * (3411434659726817922025 : Int) * (14071386233727317834222630511628535175026487911120883117147447754339449 : Int) = (39701889159143600549584952068671847812038928018433179087903765625 : Int) * 58285150541837125173036275166303467889955101201 * 241423177308718901660649 := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogP2 * (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (39701889159143600549584952068671847812038928018433179087903765625) (14071386233727317834222630511628535175026487911120883117147447754339449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14071386233727317834222630511628535175026487911120883117147447754339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14071386233727317834222630511628535175026487911120883117147447754339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39701889159143600549584952068671847812038928018433179087903765625 : Int) * 14071386233727317834222630511628535175026487911120883117147447754339449 = (39701889159143600549584952068671847812038928018433179087903765625 : Int) * 14071386233727317834222630511628535175026487911120883117147447754339449 := rfl
  have hBridge19 : (q11EdgeS002G021082P03LogP2 * (q11EdgeS002G021082P03LogY ^ 2)) = q11EdgeS002G021082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 2 q11EdgeS002G021082P03LogP2 q11EdgeS002G021082P03LogP3 q11EdgeS002G021082P03LogP2_exact hBridge19
theorem q11EdgeS002G021082P03LogP4_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P03LogP4 := by
  have hBridge1 : q11EdgeS002G021082P03LogP4 = N3.frac (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625) (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401) := rfl
  have hBridge2 : q11EdgeS002G021082P03LogP3 = N3.frac (39701889159143600549584952068671847812038928018433179087903765625) (14071386233727317834222630511628535175026487911120883117147447754339449) := rfl
  have hBridge3 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt4 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge8 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge10 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge9.trans hBridge8
  have hInt11 : (14071386233727317834222630511628535175026487911120883117147447754339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39701889159143600549584952068671847812038928018433179087903765625 : Int) * (3411434659726817922025 : Int) * (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 : Int) = (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625 : Int) * 14071386233727317834222630511628535175026487911120883117147447754339449 * 241423177308718901660649 := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogP3 * (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625) (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625 : Int) * 3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 = (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625 : Int) * 3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 := rfl
  have hBridge19 : (q11EdgeS002G021082P03LogP3 * (q11EdgeS002G021082P03LogY ^ 2)) = q11EdgeS002G021082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 3 q11EdgeS002G021082P03LogP3 q11EdgeS002G021082P03LogP4 q11EdgeS002G021082P03LogP3_exact hBridge19
theorem q11EdgeS002G021082P03LogP5_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P03LogP5 := by
  have hBridge1 : q11EdgeS002G021082P03LogP5 = N3.frac (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625) (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249) := rfl
  have hBridge2 : q11EdgeS002G021082P03LogP4 = N3.frac (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625) (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401) := rfl
  have hBridge3 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt4 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge8 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge10 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge9.trans hBridge8
  have hInt11 : (3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135440400734134890252021179831946872562324214027652314456795067830722696619735125390625 : Int) * (3411434659726817922025 : Int) * (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 : Int) = (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625 : Int) * 3397158773684616526145860722799125886551521495005797361844498940363459950144409887682151642401 * 241423177308718901660649 := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogP4 * (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625) (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625 : Int) * 820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 = (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625 : Int) * 820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 := rfl
  have hBridge19 : (q11EdgeS002G021082P03LogP4 * (q11EdgeS002G021082P03LogY ^ 2)) = q11EdgeS002G021082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 4 q11EdgeS002G021082P03LogP4 q11EdgeS002G021082P03LogP5 q11EdgeS002G021082P03LogP4_exact hBridge19
theorem q11EdgeS002G021082P03LogP6_exact : (q11EdgeS002G021082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P03LogP6 := by
  have hBridge1 : q11EdgeS002G021082P03LogP6 = N3.frac (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625) (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601) := rfl
  have hBridge2 : q11EdgeS002G021082P03LogP5 = N3.frac (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625) (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249) := rfl
  have hBridge3 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hInt4 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge8 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge10 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge9.trans hBridge8
  have hInt11 : (820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462046077391717319606723503099800818987513425954813062483397063540653010108501344968449414114191878916015625 : Int) * (3411434659726817922025 : Int) * (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 : Int) = (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625 : Int) * 820152864965131243147589342331837415777558421621445346155160388487098102946003320692714680125938868221707521701578249 * 241423177308718901660649 := rfl
  have hBridge15 : (q11EdgeS002G021082P03LogP5 * (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625) (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625 : Int) * 198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 = (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625 : Int) * 198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 := rfl
  have hBridge19 : (q11EdgeS002G021082P03LogP5 * (q11EdgeS002G021082P03LogY ^ 2)) = q11EdgeS002G021082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03LogY ^ 2) 5 q11EdgeS002G021082P03LogP5 q11EdgeS002G021082P03LogP6 q11EdgeS002G021082P03LogP5_exact hBridge19
def q11EdgeS002G021082P03LogPositive : QI := ⟨((315400749283 : Rat) / 274877906944), ((1261602997139 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P03LogPositive_exact : logPos q11EdgeS002G021082P03LogArgument q11EdgeS002G021082P03LogK = q11EdgeS002G021082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P03LogArgument q11EdgeS002G021082P03LogK q11EdgeS002G021082P03LogDown q11EdgeS002G021082P03LogUp q11EdgeS002G021082P03LogY q11EdgeS002G021082P03LogH0 q11EdgeS002G021082P03LogP6 q11EdgeS002G021082P03LogPositive
    q11EdgeS002G021082P03LogDown_exact q11EdgeS002G021082P03LogUp_exact q11EdgeS002G021082P03LogY_exact q11EdgeS002G021082P03LogH0_exact q11EdgeS002G021082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03LogDown = N3.frac (216470418899) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G021082P03LogUp = N3.frac (865881675597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P03LogY = N3.frac (-58407488045) (491348325843) := rfl
  have hBridge7 : q11EdgeS002G021082P03LogH0 = N3.frac (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148) (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173) := rfl
  have hBridge8 : q11EdgeS002G021082P03LogP6 = N3.frac (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625) (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216470418899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216470418898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491348325843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491348325842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58407488045 : Int) * 1 < (0 : Int) * 491348325843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58407488044 rfl
  have hBridge16 : q11EdgeS002G021082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082P03LogY) = N3.frac (58407488045) (491348325843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58407488045) (491348325843))
  have hInt18 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58407488045 : Int) * (63451774015127747222998596570415240727239378748856423484715370540650107894812343692205589859794994918791548847542113148 : Int) * (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) = (-3706058732222615545075072478238306173462031120127058612104970245080766363394212081720929149418149391870153135159849501325847315660 : Int) * 491348325843 * 63151770602315105722364379359551481014871998464851291653947349913506553926842255693339030369697292853071479171021525173 := rfl
  have hBridge22 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0) = N3.frac (-3706058732222615545075072478238306173462031120127058612104970245080766363394212081720929149418149391870153135159849501325847315660) (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3706058732222615545075072478238306173462031120127058612104970245080766363394212081720929149418149391870153135159849501325847315660 : Int) * (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) = (-7412117464445231090150144956476612346924062240254117224209940490161532726788424163441858298836298783740306270319699002651694631320 : Int) * 1 * 31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) = N3.frac (-7412117464445231090150144956476612346924062240254117224209940490161532726788424163441858298836298783740306270319699002651694631320) (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97288889953572459213773179534714082886368829098380828842535217838822867619609512709218012981494526169858880218963523874597701049159736640763229575020643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58407488045 : Int) * (1576240002804924153486607122087316016632314466977977121896059286242918073962423148692105860134284051863232700806415761054931640625 : Int) * (97288889953572459213773179534714082886368829098380828842535217838822867619609512709218012981494526169858880218963523874597701049159736640763229575020643 : Int) = (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * 491348325843 * 198003910538730670608520389708729330382697455182668780082938994915481384628427715648472900950322504241236619955102224582624812501410317623601 := rfl
  have hBridge32 : ((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) = N3.frac (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125) (97288889953572459213773179534714082886368829098380828842535217838822867619609512709218012981494526169858880218963523874597701049159736640763229575020643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491348325843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58407488045 : Int) * (-58407488045 : Int) * (241423177308718901660649 : Int) = (3411434659726817922025 : Int) * 491348325843 * 491348325843 := rfl
  have hBridge37 : (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) = N3.frac (3411434659726817922025) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082P03LogY ^ 2) = (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogY) := pow_two q11EdgeS002G021082P03LogY
  have hBridge39 : (q11EdgeS002G021082P03LogY ^ 2) = N3.frac (3411434659726817922025) (241423177308718901660649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241423177308718901660649 - (3411434659726817922025 : Int) * 1) * (241423177308718901660649 : Int) = (238011742648992083738624 : Int) * 1 * 241423177308718901660649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2)) = N3.frac (238011742648992083738624) (241423177308718901660649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (97288889953572459213773179534714082886368829098380828842535217838822867619609512709218012981494526169858880218963523874597701049159736640763229575020643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241423177308718901660649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (95914147499704592514970061247168608974303486916615797170443147164118917382566147767473184446943493716857344506511950957025235176370413196336240649043968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (238011742648992083738624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * 241423177308718901660649 * (95914147499704592514970061247168608974303486916615797170443147164118917382566147767473184446943493716857344506511950957025235176370413196336240649043968 : Int) = (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * 97288889953572459213773179534714082886368829098380828842535217838822867619609512709218012981494526169858880218963523874597701049159736640763229575020643 * (238011742648992083738624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))) = N3.frac (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125) (95914147499704592514970061247168608974303486916615797170443147164118917382566147767473184446943493716857344506511950957025235176370413196336240649043968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95914147499704592514970061247168608974303486916615797170443147164118917382566147767473184446943493716857344506511950957025235176370413196336240649043968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * (47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 : Int) = (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * 1 * 95914147499704592514970061247168608974303486916615797170443147164118917382566147767473184446943493716857344506511950957025235176370413196336240649043968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2)))) = N3.frac (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125) (47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G021082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G021082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865881675597 : Int) * 274877906944 - (216470418899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G021082P03LogUp - q11EdgeS002G021082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865881675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216470418899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (865881675596 : Int) = (1 : Int) * 1099511627776 * (216470418899 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082P03LogUp - q11EdgeS002G021082P03LogDown) / q11EdgeS002G021082P03LogDown) = N3.frac (1) (865881675596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (527527811248375258832335336859427349358669178041386884437437309402654045604113812721102514458189215442715394785815730263638793470037272579849323569741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7412117464445231090150144956476612346924062240254117224209940490161532726788424163441858298836298783740306270319699002651694631320 : Int) * 47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 - (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * 31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839) * (527527811248375258832335336859427349358669178041386884437437309402654045604113812721102514458189215442715394785815730263638793470037272579849323569741824 : Int) = (-126012213888986854519243805778924509237264912398681483745513167391374321661413726032068953809502628477470968216532531364202510889303137448475432942402495 : Int) * 31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 * 47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) = N3.frac (-126012213888986854519243805778924509237264912398681483745513167391374321661413726032068953809502628477470968216532531364202510889303137448475432942402495) (527527811248375258832335336859427349358669178041386884437437309402654045604113812721102514458189215442715394785815730263638793470037272579849323569741824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (527527811248375258832335336859427349358669178041386884437437309402654045604113812721102514458189215442715394785815730263638793470037272579849323569741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (251544862388789777198951404981340098075232113857930605143278746320082686235482126579810387829870803567273805039317956096476933226603161134648000512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-126012213888986854519243805778924509237264912398681483745513167391374321661413726032068953809502628477470968216532531364202510889303137448475432942402495 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 527527811248375258832335336859427349358669178041386884437437309402654045604113812721102514458189215442715394785815730263638793470037272579849323569741824) * (251544862388789777198951404981340098075232113857930605143278746320082686235482126579810387829870803567273805039317956096476933226603161134648000512000000000000000000000 : Int) = (288627918328549276807141958250426617933901658328091306470646300107647353732476335217903323206952196631872768097603185769837883294035164311676737498587923487809712046133 : Int) * 527527811248375258832335336859427349358669178041386884437437309402654045604113812721102514458189215442715394785815730263638793470037272579849323569741824 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogK : Rat) * L2.lo)) = N3.frac (288627918328549276807141958250426617933901658328091306470646300107647353732476335217903323206952196631872768097603185769837883294035164311676737498587923487809712046133) (251544862388789777198951404981340098075232113857930605143278746320082686235482126579810387829870803567273805039317956096476933226603161134648000512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7412117464445231090150144956476612346924062240254117224209940490161532726788424163441858298836298783740306270319699002651694631320 : Int) * 47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 + (92064219119879373961900750550926765687588928390696746025427590493844470370874655836465430411667637853835923947403790423115496388096923828125 : Int) * 31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839) * (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 : Int) = (-42004071295653813899535486517254230908381507851184842440305946326271638223516382561303237127033463002804760061249380345786542499998198842645766872727915 : Int) * 31029516759468710936633286961933364748028555030644348234123148882467956125562139834471867778759698202045960271093071873870030945839 * 47957073749852296257485030623584304487151743458307898585221573582059458691283073883736592223471746858428672253255975478512617588185206598168120324521984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) = N3.frac (-42004071295653813899535486517254230908381507851184842440305946326271638223516382561303237127033463002804760061249380345786542499998198842645766872727915) (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865881675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42004071295653813899535486517254230908381507851184842440305946326271638223516382561303237127033463002804760061249380345786542499998198842645766872727915 : Int) * 865881675596 + (1 : Int) * 175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608) * (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 : Int) = (-42004071295450734646670569165927575676615432424862523317516226320979761231993732931852186063864189821026765292151296689172051013719419079039082754965867 : Int) * 175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 * 865881675596 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogUp - q11EdgeS002G021082P03LogDown) / q11EdgeS002G021082P03LogDown)) = N3.frac (-42004071295450734646670569165927575676615432424862523317516226320979761231993732931852186063864189821026765292151296689172051013719419079039082754965867) (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83848287462929925732983801660446699358410704619310201714426248773360895411827375526603462609956934522424601679772652032158977742201053711549333504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42004071295450734646670569165927575676615432424862523317516226320979761231993732931852186063864189821026765292151296689172051013719419079039082754965867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608) * (83848287462929925732983801660446699358410704619310201714426248773360895411827375526603462609956934522424601679772652032158977742201053711549333504000000000000000000000 : Int) = (96209306109935192034234766313622349958165648200334884014004175877232658848615902775162711744185209228318232970304447169488087537061205638002865419877947086249480546969 : Int) * 175842603749458419610778445619809116452889726013795628145812436467551348534704604240367504819396405147571798261938576754546264490012424193283107856580608 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogUp - q11EdgeS002G021082P03LogDown) / q11EdgeS002G021082P03LogDown)) + ((q11EdgeS002G021082P03LogK : Rat) * L2.hi)) = N3.frac (96209306109935192034234766313622349958165648200334884014004175877232658848615902775162711744185209228318232970304447169488087537061205638002865419877947086249480546969) (83848287462929925732983801660446699358410704619310201714426248773360895411827375526603462609956934522424601679772652032158977742201053711549333504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (251544862388789777198951404981340098075232113857930605143278746320082686235482126579810387829870803567273805039317956096476933226603161134648000512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1261602997132 : Int) * 251544862388789777198951404981340098075232113857930605143278746320082686235482126579810387829870803567273805039317956096476933226603161134648000512000000000000000000000 ≤ (288627918328549276807141958250426617933901658328091306470646300107647353732476335217903323206952196631872768097603185769837883294035164311676737498587923487809712046133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167916562368650166153821465418987063284336348663874351379313171428111354730132870643543141715382266245263117498080439468536940657856995215195723953399784785530436190208 rfl
  have hInt115 : (288627918328549276807141958250426617933901658328091306470646300107647353732476335217903323206952196631872768097603185769837883294035164311676737498587923487809712046133 : Int) * 1099511627776 < ((1261602997132 : Int)+1) * 251544862388789777198951404981340098075232113857930605143278746320082686235482126579810387829870803567273805039317956096476933226603161134648000512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83628300020139611045129939562353034790895765194056253763965574891971331505349255936267246114488537322010687541237516627939992568746165919452276558600215214469563809791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogK : Rat) * L2.lo))) = N3.frac (1261602997132) 1099511627776 := root129_rdn_cert (1261602997132 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83848287462929925732983801660446699358410704619310201714426248773360895411827375526603462609956934522424601679772652032158977742201053711549333504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1261602997139 : Int)-1) * 83848287462929925732983801660446699358410704619310201714426248773360895411827375526603462609956934522424601679772652032158977742201053711549333504000000000000000000000 < (96209306109935192034234766313622349958165648200334884014004175877232658848615902775162711744185209228318232970304447169488087537061205638002865419877947086249480546969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13321023824500949596984026966470739732201477494390773906971724021391447079349451136963026853619018292427063397110208060263270909241089369543796495362623032332013010943 rfl
  have hInt119 : (96209306109935192034234766313622349958165648200334884014004175877232658848615902775162711744185209228318232970304447169488087537061205638002865419877947086249480546969 : Int) * 1099511627776 ≤ (1261602997139 : Int) * 83848287462929925732983801660446699358410704619310201714426248773360895411827375526603462609956934522424601679772652032158977742201053711549333504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70527263638428976135999774693975959626209227124919427807454524751969448332477924389640435756337916229997538282662443971895706832959964342005537008637376967667986989056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogUp - q11EdgeS002G021082P03LogDown) / q11EdgeS002G021082P03LogDown)) + ((q11EdgeS002G021082P03LogK : Rat) * L2.hi))) = N3.frac (1261602997139) 1099511627776 := root129_rup_cert (1261602997139 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082P03LogPositive.lo = N3.frac (315400749283) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G021082P03LogPositive.hi = N3.frac (1261602997139) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1261602997132 : Int) * 274877906944 = (315400749283 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogK : Rat) * L2.lo))) = q11EdgeS002G021082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1261602997139 : Int) * 1099511627776 = (1261602997139 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082P03LogY * q11EdgeS002G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P03LogY) * q11EdgeS002G021082P03LogP6) / ((1 : Rat) - (q11EdgeS002G021082P03LogY ^ 2))))) + ((q11EdgeS002G021082P03LogUp - q11EdgeS002G021082P03LogDown) / q11EdgeS002G021082P03LogDown)) + ((q11EdgeS002G021082P03LogK : Rat) * L2.hi))) = q11EdgeS002G021082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082P03LogValue : QI := ⟨((315400749283 : Rat) / 274877906944), ((1261602997139 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P03LogValue_exact : logI q11EdgeS002G021082P03LogArgument = q11EdgeS002G021082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P03LogArgument q11EdgeS002G021082P03LogK q11EdgeS002G021082P03LogPositive q11EdgeS002G021082P03LogValue q11EdgeS002G021082P03LogK_exact q11EdgeS002G021082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03LogArgument = N3.frac (4982051253102092977360906904435823265119601) (1581573856263027946702179580734422251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581573856263027946702179580734422251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581573856263027946702179580734422251562499 rfl
  have hInt7 : (0 : Int) * 1581573856263027946702179580734422251562500 < (4982051253102092977360906904435823265119601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4982051253102092977360906904435823265119600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P03LogPositive.lo = N3.frac (315400749283) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G021082P03LogPositive.hi = N3.frac (1261602997139) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G021082P03LogValue.lo = N3.frac (315400749283) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G021082P03LogValue.hi = N3.frac (1261602997139) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315400749283 : Int) * 274877906944 = (315400749283 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G021082P03LogPositive.lo = q11EdgeS002G021082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1261602997139 : Int) * 1099511627776 = (1261602997139 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G021082P03LogPositive.hi = q11EdgeS002G021082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P03AtanMagnitude : Rat := ((2220853519046059460199 : Rat) / 223295544162500000000)
def q11EdgeS002G021082P03AtanReduced : Rat := ((223295544162500000000 : Rat) / 2220853519046059460199)
def q11EdgeS002G021082P03AtanRatio : Rat := ((223295544162500000000 : Rat) / 2220853519046059460199)
def q11EdgeS002G021082P03AtanDown : Rat := ((110550311009 : Rat) / 1099511627776)
def q11EdgeS002G021082P03AtanUp : Rat := ((55275155505 : Rat) / 549755813888)
def q11EdgeS002G021082P03AtanIndex : Nat := 0
theorem q11EdgeS002G021082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P03AtanArgument = q11EdgeS002G021082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P03AtanArgument = N3.frac (2220853519046059460199) (223295544162500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223295544162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223295544162499999999 rfl
  have hInt5 : (0 : Int) * 223295544162500000000 ≤ (2220853519046059460199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220853519046059460199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P03AtanMagnitude = N3.frac (2220853519046059460199) (223295544162500000000) := rfl
  have hInt8 : (223295544162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223295544162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2220853519046059460199 : Int) * 223295544162500000000 = (2220853519046059460199 : Int) * 223295544162500000000 := rfl
  have hBridge11 : q11EdgeS002G021082P03AtanArgument = q11EdgeS002G021082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P03AtanMagnitude = q11EdgeS002G021082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P03AtanMagnitude = N3.frac (2220853519046059460199) (223295544162500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223295544162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223295544162499999999 rfl
  have hInt5 : (1 : Int) * 223295544162500000000 < (2220853519046059460199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997557974883559460198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223295544162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223295544162500000000 * (2220853519046059460199 : Int) = (223295544162500000000 : Int) * 1 * (2220853519046059460199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P03AtanMagnitude) = N3.frac (223295544162500000000) (2220853519046059460199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P03AtanReduced = N3.frac (223295544162500000000) (2220853519046059460199) := rfl
  have hInt14 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223295544162500000000 : Int) * 2220853519046059460199 = (223295544162500000000 : Int) * 2220853519046059460199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P03AtanMagnitude) = q11EdgeS002G021082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P03AtanIndex_exact : atIdx q11EdgeS002G021082P03AtanReduced = q11EdgeS002G021082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P03AtanReduced = N3.frac (223295544162500000000) (2220853519046059460199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2220853519046059460199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2220853519046059460198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223295544162500000000 : Int) * 8 < (1 : Int) * 2220853519046059460199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434489165746059460198 rfl
  have hBridge13 : q11EdgeS002G021082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082P03AtanIndex]
theorem q11EdgeS002G021082P03AtanRatio_exact : (q11EdgeS002G021082P03AtanReduced - (q11EdgeS002G021082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P03AtanReduced * ((q11EdgeS002G021082P03AtanIndex : Rat) / 4)) = q11EdgeS002G021082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P03AtanReduced = N3.frac (223295544162500000000) (2220853519046059460199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223295544162500000000 : Int) * 1 - (0 : Int) * 2220853519046059460199) * (2220853519046059460199 : Int) = (223295544162500000000 : Int) * 2220853519046059460199 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082P03AtanReduced - ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (223295544162500000000) (2220853519046059460199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223295544162500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2220853519046059460199 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082P03AtanReduced * ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P03AtanReduced * ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223295544162500000000 : Int) * 1 * (2220853519046059460199 : Int) = (223295544162500000000 : Int) * 2220853519046059460199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P03AtanReduced - ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P03AtanReduced * ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223295544162500000000) (2220853519046059460199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P03AtanRatio = N3.frac (223295544162500000000) (2220853519046059460199) := rfl
  have hInt35 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2220853519046059460199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223295544162500000000 : Int) * 2220853519046059460199 = (223295544162500000000 : Int) * 2220853519046059460199 := rfl
  have hBridge38 : ((q11EdgeS002G021082P03AtanReduced - ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P03AtanReduced * ((q11EdgeS002G021082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P03AtanDown_exact : rdn q11EdgeS002G021082P03AtanRatio = q11EdgeS002G021082P03AtanDown := by
  have hBridge1 : q11EdgeS002G021082P03AtanRatio = N3.frac (223295544162500000000) (2220853519046059460199) := rfl
  have hInt2 : 0 < (2220853519046059460199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110550311009 : Int) * 2220853519046059460199 ≤ (223295544162500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1264091336693892969209 rfl
  have hInt4 : (223295544162500000000 : Int) * 1099511627776 < ((110550311009 : Int)+1) * 2220853519046059460199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956762182352166490989 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P03AtanRatio) = N3.frac (110550311009) 1099511627776 := root129_rdn_cert (110550311009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110550311009 : Int) * 1099511627776 = (110550311009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P03AtanRatio) = q11EdgeS002G021082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P03AtanUp_exact : rup q11EdgeS002G021082P03AtanRatio = q11EdgeS002G021082P03AtanUp := by
  have hBridge1 : q11EdgeS002G021082P03AtanRatio = N3.frac (223295544162500000000) (2220853519046059460199) := rfl
  have hInt2 : 0 < (2220853519046059460199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110550311010 : Int)-1) * 2220853519046059460199 < (223295544162500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1264091336693892969208 rfl
  have hInt4 : (223295544162500000000 : Int) * 1099511627776 ≤ (110550311010 : Int) * 2220853519046059460199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956762182352166490990 rfl
  have hBridge5 : (rup q11EdgeS002G021082P03AtanRatio) = N3.frac (110550311010) 1099511627776 := root129_rup_cert (110550311010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P03AtanUp = N3.frac (55275155505) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110550311010 : Int) * 549755813888 = (55275155505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P03AtanRatio) = q11EdgeS002G021082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P03AtanH0 : Rat := ((8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G021082P03AtanH1 : Rat := ((2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G021082P03AtanH2 : Rat := ((1215652490080468655901173192948831620295225755308190800047902867678442751493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G021082P03AtanH3 : Rat := ((143560417588468140301213538710291989152574658840255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G021082P03AtanH4 : Rat := ((13188191674383241282385207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G021082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P03AtanP1 : Rat := ((12221371264186626598081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082P03AtanP2 : Rat := ((149361915577086623581805251375879287112882561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082P03AtanP3 : Rat := ((1825407422997675344468472650881590487527129851186115840589100965441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082P03AtanP4 : Rat := ((22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082P03AtanP5 : Rat := ((272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082P03AtanP6 : Rat := ((3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082P03AtanH6_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 6 0 = q11EdgeS002G021082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P03AtanH5_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 5 1 = q11EdgeS002G021082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12221371264186626598081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH6)) = q11EdgeS002G021082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P03AtanDown ^ 2) 5 0 q11EdgeS002G021082P03AtanH6 q11EdgeS002G021082P03AtanH5 q11EdgeS002G021082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2367e7dbafafec86 : q11EdgeS002G021082P03AtanH4 = N3.frac (13188191674383241282385207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanH4_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 4 2 = q11EdgeS002G021082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH4 = N3.frac (13188191674383241282385207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2367e7dbafafec86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12221371264186626598081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12221371264186626598081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH5) = N3.frac (-12221371264186626598081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12221371264186626598081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13188191674383241282385207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH5)) = N3.frac (13188191674383241282385207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13188191674383241282385207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13188191674383241282385207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH5)) = q11EdgeS002G021082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P03AtanDown ^ 2) 4 1 q11EdgeS002G021082P03AtanH5 q11EdgeS002G021082P03AtanH4 q11EdgeS002G021082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f75b51a2e3118b92 : q11EdgeS002G021082P03AtanH3 = N3.frac (143560417588468140301213538710291989152574658840255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanH3_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 3 3 = q11EdgeS002G021082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH3 = N3.frac (143560417588468140301213538710291989152574658840255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f75b51a2e3118b92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P03AtanH4 = N3.frac (13188191674383241282385207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2367e7dbafafec86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12221371264186626598081 : Int) * (13188191674383241282385207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-161177786755892657278751389802861399051808987767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH4) = N3.frac (-161177786755892657278751389802861399051808987767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-161177786755892657278751389802861399051808987767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143560417588468140301213538710291989152574658840255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH4)) = N3.frac (143560417588468140301213538710291989152574658840255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143560417588468140301213538710291989152574658840255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143560417588468140301213538710291989152574658840255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH4)) = q11EdgeS002G021082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P03AtanDown ^ 2) 3 2 q11EdgeS002G021082P03AtanH4 q11EdgeS002G021082P03AtanH3 q11EdgeS002G021082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_90549f9a40f37221 : q11EdgeS002G021082P03AtanH2 = N3.frac (1215652490080468655901173192948831620295225755308190800047902867678442751493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanH2_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 2 4 = q11EdgeS002G021082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH2 = N3.frac (1215652490080468655901173192948831620295225755308190800047902867678442751493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90549f9a40f37221
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P03AtanH3 = N3.frac (143560417588468140301213538710291989152574658840255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f75b51a2e3118b92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12221371264186626598081 : Int) * (143560417588468140301213538710291989152574658840255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1754505162190336900010395013202182234644117045322627586074045963468550655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH3) = N3.frac (-1754505162190336900010395013202182234644117045322627586074045963468550655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1754505162190336900010395013202182234644117045322627586074045963468550655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215652490080468655901173192948831620295225755308190800047902867678442751493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH3)) = N3.frac (1215652490080468655901173192948831620295225755308190800047902867678442751493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215652490080468655901173192948831620295225755308190800047902867678442751493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215652490080468655901173192948831620295225755308190800047902867678442751493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH3)) = q11EdgeS002G021082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P03AtanDown ^ 2) 2 3 q11EdgeS002G021082P03AtanH3 q11EdgeS002G021082P03AtanH2 q11EdgeS002G021082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9c467e945c1dcb28 : q11EdgeS002G021082P03AtanH1 = N3.frac (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanH1_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 1 5 = q11EdgeS002G021082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH1 = N3.frac (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c467e945c1dcb28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P03AtanH2 = N3.frac (1215652490080468655901173192948831620295225755308190800047902867678442751493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90549f9a40f37221
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12221371264186626598081 : Int) * (1215652490080468655901173192948831620295225755308190800047902867678442751493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14856940409506357767555716547384964724987464304315599607133671307236316439398795358082851873684933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH2) = N3.frac (-14856940409506357767555716547384964724987464304315599607133671307236316439398795358082851873684933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14856940409506357767555716547384964724987464304315599607133671307236316439398795358082851873684933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH2)) = N3.frac (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH2)) = q11EdgeS002G021082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P03AtanDown ^ 2) 1 4 q11EdgeS002G021082P03AtanH2 q11EdgeS002G021082P03AtanH1 q11EdgeS002G021082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a249d909936c16f : q11EdgeS002G021082P03AtanH0 = N3.frac (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanH0_exact : hsum (-q11EdgeS002G021082P03AtanDown ^ 2) 0 6 = q11EdgeS002G021082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge8 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (-12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P03AtanH0 = N3.frac (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a249d909936c16f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P03AtanH1 = N3.frac (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c467e945c1dcb28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12221371264186626598081 : Int) * (2452208086079144787398694354078447727641136259017618349681699385727427466837241039918438358538060347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29969345437013745787301463295447444585042243547477231859332861391059530805390187803972193198592156647683724571120892394107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH1) = N3.frac (-29969345437013745787301463295447444585042243547477231859332861391059530805390187803972193198592156647683724571120892394107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29969345437013745787301463295447444585042243547477231859332861391059530805390187803972193198592156647683724571120892394107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH1)) = N3.frac (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P03AtanDown ^ 2)) * q11EdgeS002G021082P03AtanH1)) = q11EdgeS002G021082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P03AtanDown ^ 2) 0 5 q11EdgeS002G021082P03AtanH1 q11EdgeS002G021082P03AtanH0 q11EdgeS002G021082P03AtanH1_exact hBridge33
theorem q11EdgeS002G021082P03AtanP0_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d0371be46ec17688 : q11EdgeS002G021082P03AtanP1 = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanP1_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP1 = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0371be46ec17688
  have hBridge2 : q11EdgeS002G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge10 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12221371264186626598081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03AtanP0 * (q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12221371264186626598081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12221371264186626598081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P03AtanP0 * (q11EdgeS002G021082P03AtanDown ^ 2)) = q11EdgeS002G021082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03AtanDown ^ 2) 0 q11EdgeS002G021082P03AtanP0 q11EdgeS002G021082P03AtanP1 q11EdgeS002G021082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_997f5b8d5a44dd7e : q11EdgeS002G021082P03AtanP2 = N3.frac (149361915577086623581805251375879287112882561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanP2_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP2 = N3.frac (149361915577086623581805251375879287112882561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_997f5b8d5a44dd7e
  have hBridge2 : q11EdgeS002G021082P03AtanP1 = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0371be46ec17688
  have hBridge3 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge10 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12221371264186626598081 : Int) * (12221371264186626598081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (149361915577086623581805251375879287112882561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03AtanP1 * (q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (149361915577086623581805251375879287112882561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149361915577086623581805251375879287112882561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (149361915577086623581805251375879287112882561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P03AtanP1 * (q11EdgeS002G021082P03AtanDown ^ 2)) = q11EdgeS002G021082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03AtanDown ^ 2) 1 q11EdgeS002G021082P03AtanP1 q11EdgeS002G021082P03AtanP2 q11EdgeS002G021082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d2f0afccbc2d8266 : q11EdgeS002G021082P03AtanP3 = N3.frac (1825407422997675344468472650881590487527129851186115840589100965441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanP3_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP3 = N3.frac (1825407422997675344468472650881590487527129851186115840589100965441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2f0afccbc2d8266
  have hBridge2 : q11EdgeS002G021082P03AtanP2 = N3.frac (149361915577086623581805251375879287112882561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_997f5b8d5a44dd7e
  have hBridge3 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge10 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149361915577086623581805251375879287112882561 : Int) * (12221371264186626598081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1825407422997675344468472650881590487527129851186115840589100965441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03AtanP2 * (q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (1825407422997675344468472650881590487527129851186115840589100965441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1825407422997675344468472650881590487527129851186115840589100965441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1825407422997675344468472650881590487527129851186115840589100965441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P03AtanP2 * (q11EdgeS002G021082P03AtanDown ^ 2)) = q11EdgeS002G021082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03AtanDown ^ 2) 2 q11EdgeS002G021082P03AtanP2 q11EdgeS002G021082P03AtanP3 q11EdgeS002G021082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a157690cae8cd4f4 : q11EdgeS002G021082P03AtanP4 = N3.frac (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanP4_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP4 = N3.frac (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a157690cae8cd4f4
  have hBridge2 : q11EdgeS002G021082P03AtanP3 = N3.frac (1825407422997675344468472650881590487527129851186115840589100965441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2f0afccbc2d8266
  have hBridge3 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge10 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1825407422997675344468472650881590487527129851186115840589100965441 : Int) * (12221371264186626598081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03AtanP3 * (q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P03AtanP3 * (q11EdgeS002G021082P03AtanDown ^ 2)) = q11EdgeS002G021082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03AtanDown ^ 2) 3 q11EdgeS002G021082P03AtanP3 q11EdgeS002G021082P03AtanP4 q11EdgeS002G021082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c2f552bd11997a0 : q11EdgeS002G021082P03AtanP5 = N3.frac (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanP5_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP5 = N3.frac (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c2f552bd11997a0
  have hBridge2 : q11EdgeS002G021082P03AtanP4 = N3.frac (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a157690cae8cd4f4
  have hBridge3 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge10 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22308981824856751771154154122163615122871834401920350956271651952744424099570486577918721 : Int) * (12221371264186626598081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03AtanP4 * (q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P03AtanP4 * (q11EdgeS002G021082P03AtanDown ^ 2)) = q11EdgeS002G021082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03AtanDown ^ 2) 4 q11EdgeS002G021082P03AtanP4 q11EdgeS002G021082P03AtanP5 q11EdgeS002G021082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_71535ace549f5d5f : q11EdgeS002G021082P03AtanP6 = N3.frac (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanP6_exact : (q11EdgeS002G021082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P03AtanP6 = N3.frac (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_71535ace549f5d5f
  have hBridge2 : q11EdgeS002G021082P03AtanP5 = N3.frac (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c2f552bd11997a0
  have hBridge3 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110550311009 : Int) * (110550311009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12221371264186626598081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P03AtanDown ^ 2) = (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanDown) := pow_two q11EdgeS002G021082P03AtanDown
  have hBridge10 : (q11EdgeS002G021082P03AtanDown ^ 2) = N3.frac (12221371264186626598081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272646349407566036396988358251031922579872224488254178863175666105570764221958571847217905280340186233552574401 : Int) * (12221371264186626598081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P03AtanP5 * (q11EdgeS002G021082P03AtanDown ^ 2)) = N3.frac (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P03AtanP5 * (q11EdgeS002G021082P03AtanDown ^ 2)) = q11EdgeS002G021082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P03AtanDown ^ 2) 5 q11EdgeS002G021082P03AtanP5 q11EdgeS002G021082P03AtanP6 q11EdgeS002G021082P03AtanP5_exact hBridge19
def q11EdgeS002G021082P03AtanSeries : QI := ⟨((15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Rat) / (45045 * 2 ^ 520)), ((15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082P03AtanShifted : QI := ⟨((15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Rat) / (45045 * 2 ^ 520)), ((15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082P03AtanPositive : QI := ⟨((4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G021082P03AtanValue : QI := ⟨((1616928799829 : Rat) / 1099511627776), ((1616928799831 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cbef0ca28ae066c1 : q11EdgeS002G021082P03AtanSeries.lo = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f24500ec6e295ff3 : q11EdgeS002G021082P03AtanSeries.hi = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanSeries_exact : atser q11EdgeS002G021082P03AtanRatio = q11EdgeS002G021082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P03AtanRatio q11EdgeS002G021082P03AtanDown q11EdgeS002G021082P03AtanUp q11EdgeS002G021082P03AtanH0 q11EdgeS002G021082P03AtanP6 q11EdgeS002G021082P03AtanSeries
    q11EdgeS002G021082P03AtanDown_exact q11EdgeS002G021082P03AtanUp_exact q11EdgeS002G021082P03AtanH0_exact q11EdgeS002G021082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03AtanDown = N3.frac (110550311009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082P03AtanUp = N3.frac (55275155505) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G021082P03AtanH0 = N3.frac (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a249d909936c16f
  have hBridge7 : q11EdgeS002G021082P03AtanP6 = N3.frac (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_71535ace549f5d5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (110550311009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110550311009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (110550311009 : Int) * (8917526482134124517370458467694988699967388328605782240098901809022284479482964551587748955917085429277720766314449172153733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (985835326030921147447236206472598580132135367884845917998662305906766271418515410695347871830848825023474304950720166672117765510346597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanH0) = N3.frac (985835326030921147447236206472598580132135367884845917998662305906766271418515410695347871830848825023474304950720166672117765510346597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (110550311009 : Int) * (3332112259935014042073669336806825800658474523871321249346236092070747898710347617301623783002186913925928600984765318363518276324481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) = N3.frac (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) / (13 : Rat)) = N3.frac (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((985835326030921147447236206472598580132135367884845917998662305906766271418515410695347871830848825023474304950720166672117765510346597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanH0) - ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) / (13 : Rat))) = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((985835326030921147447236206472598580132135367884845917998662305906766271418515410695347871830848825023474304950720166672117765510346597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (368366046652717652480026356473821363216879795605477758810976837901961939033662159099196618571602891061661320027994069615963844367126975950511329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15493423133852101152728086075846158720432407728599596237115506068607337878103443298763184527814007572620594369565505926998890250949989441558468237054788676034921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanH0) + ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) / (13 : Rat))) = N3.frac (15493423133852101152728086075846158720432407728599596237115506068607337878103443298763184527814007572620594369565505926998890250949989441558468237054788676034921) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55275155505 : Int) * 1099511627776 - (110550311009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G021082P03AtanUp - q11EdgeS002G021082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15493423133852101152728086075846158720432407728599596237115506068607337878103443298763184527814007572620594369565505926998890250949989441558468237054788676034921 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanH0) + ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P03AtanUp - q11EdgeS002G021082P03AtanDown)) = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082P03AtanSeries.lo = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbef0ca28ae066c1
  have hBridge52 : q11EdgeS002G021082P03AtanSeries.hi = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f24500ec6e295ff3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanH0) - ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) / (13 : Rat))) = q11EdgeS002G021082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanH0) + ((q11EdgeS002G021082P03AtanDown * q11EdgeS002G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P03AtanUp - q11EdgeS002G021082P03AtanDown)) = q11EdgeS002G021082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ebdb3073b9ae4279 : q11EdgeS002G021082P03AtanShifted.lo = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e001d67e052b8cc2 : q11EdgeS002G021082P03AtanShifted.hi = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanShifted_exact : atanS q11EdgeS002G021082P03AtanReduced = q11EdgeS002G021082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P03AtanReduced q11EdgeS002G021082P03AtanRatio q11EdgeS002G021082P03AtanIndex q11EdgeS002G021082P03AtanSeries q11EdgeS002G021082P03AtanShifted
    q11EdgeS002G021082P03AtanIndex_exact q11EdgeS002G021082P03AtanRatio_exact q11EdgeS002G021082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03AtanSeries.lo = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbef0ca28ae066c1
  have hBridge5 : q11EdgeS002G021082P03AtanSeries.hi = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f24500ec6e295ff3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082P03AtanSeries.lo) = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082P03AtanSeries.hi) = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082P03AtanShifted.lo = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebdb3073b9ae4279
  have hBridge17 : q11EdgeS002G021082P03AtanShifted.hi = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e001d67e052b8cc2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082P03AtanSeries.lo) = q11EdgeS002G021082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082P03AtanSeries.hi) = q11EdgeS002G021082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5cc83a401eef888f : q11EdgeS002G021082P03AtanPositive.lo = N3.frac (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_897fd7e39bcf075e : q11EdgeS002G021082P03AtanPositive.hi = N3.frac (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P03AtanPositive_exact : atanP q11EdgeS002G021082P03AtanMagnitude = q11EdgeS002G021082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P03AtanMagnitude q11EdgeS002G021082P03AtanReduced q11EdgeS002G021082P03AtanShifted q11EdgeS002G021082P03AtanPositive
    q11EdgeS002G021082P03AtanReduced_exact q11EdgeS002G021082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03AtanMagnitude = N3.frac (2220853519046059460199) (223295544162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223295544162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223295544162499999999 rfl
  have hInt7 : (1 : Int) * 223295544162500000000 < (2220853519046059460199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997557974883559460198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P03AtanShifted.lo = N3.frac (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebdb3073b9ae4279
  have hBridge24 : q11EdgeS002G021082P03AtanShifted.hi = N3.frac (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e001d67e052b8cc2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15493423133992720316177069945908742767648440904842041840451849694097788603349768168738320870172326761033089365406400331111254012278314895622941777866410517012841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P03AtanShifted.hi) = N3.frac (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15493423133849548376024782742514472137782044146552503260131960107738777808616782702525681249051450140053893161530448614051096252047550812117004047111451632524951 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P03AtanShifted.lo) = N3.frac (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P03AtanPositive.lo = N3.frac (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cc83a401eef888f
  have hBridge46 : q11EdgeS002G021082P03AtanPositive.hi = N3.frac (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_897fd7e39bcf075e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P03AtanShifted.hi) = q11EdgeS002G021082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P03AtanShifted.lo) = q11EdgeS002G021082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P03AtanValue_exact : atanI q11EdgeS002G021082P03AtanArgument = q11EdgeS002G021082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P03AtanArgument q11EdgeS002G021082P03AtanMagnitude q11EdgeS002G021082P03AtanPositive q11EdgeS002G021082P03AtanValue
    q11EdgeS002G021082P03AtanMagnitude_exact q11EdgeS002G021082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03AtanArgument = N3.frac (2220853519046059460199) (223295544162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223295544162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223295544162499999999 rfl
  have hInt7 : (0 : Int) * 223295544162500000000 ≤ (2220853519046059460199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220853519046059460199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P03AtanPositive.lo = N3.frac (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cc83a401eef888f
  have hBridge10 : q11EdgeS002G021082P03AtanPositive.hi = N3.frac (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_897fd7e39bcf075e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1616928799829 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2217668664519902939424131029706173321752604610949809026213788681656355510885951491840653314356392498139267171620420546515240272030267086248736318574400518080112748749737951232 rfl
  have hInt13 : (4336761001370033645100713454693167452928236551631408622420988897621781796404152088777902508391976242708050671187760309832224866600431929037343037990495127099783848417864749307 : Int) * 1099511627776 < ((1616928799829 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 731328934133731271270751568165810754479368208330388042631708511861451426295019814653684711820014557037966642110098321456963554391921064353007351930868320319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P03AtanPositive.lo) = N3.frac (1616928799829) 1099511627776 := root129_rdn_cert (1616928799829 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1616928799831 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2271204288421048610472125316585982756222060146242623351000800329139130719556694158182975452059313232914613404076796343936665935800515482486807251643917657785878453218101428223 rfl
  have hInt17 : (4336761001372764433158524223390824635934423915485360877174094897932610935639618463795262654015397819458784007663322210316930573027001623968976856247418363470618837827519999749 : Int) * 1099511627776 ≤ (1616928799831 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 677793310232585600222757281286001320009912673037573717844696864378676217624277148311362574117093822262620409653722524035537890621672668114936418861351180614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G021082P03AtanPositive.hi) = N3.frac (1616928799831) 1099511627776 := root129_rup_cert (1616928799831 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P03AtanValue.lo = N3.frac (1616928799829) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082P03AtanValue.hi = N3.frac (1616928799831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616928799829 : Int) * 1099511627776 = (1616928799829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P03AtanPositive.lo) = q11EdgeS002G021082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616928799831 : Int) * 1099511627776 = (1616928799831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P03AtanPositive.hi) = q11EdgeS002G021082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P03 : EV := ⟨⟨((-270308557537 : Rat) / 549755813888), ((-540617115067 : Rat) / 1099511627776)⟩, ⟨((315400749283 : Rat) / 549755813888), ((1261602997139 : Rat) / 2199023255552)⟩, ⟨((1616928799829 : Rat) / 1099511627776), ((1616928799831 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082P03AtU_exact : edge q11EdgeS002G021082P03U q11EdgeS002G021082Y = q11EdgeS002G021082P03 := by
  refine q11Edge082_exact q11EdgeS002G021082P03U q11EdgeS002G021082Y q11EdgeS002G021082P03LogArgument q11EdgeS002G021082P03AtanArgument q11EdgeS002G021082P03LogValue q11EdgeS002G021082P03AtanValue q11EdgeS002G021082P03
    q11EdgeS002G021082P03LogArgument_exact q11EdgeS002G021082P03AtanArgument_exact q11EdgeS002G021082P03LogValue_exact q11EdgeS002G021082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P03U = N3.frac (2220853519046059460199) (1257606399579386661250) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (1257606399579386661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257606399579386661249 rfl
  have hInt18 : (0 : Int) * 1257606399579386661250 ≤ (2220853519046059460199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220853519046059460199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P03LogValue.lo = N3.frac (315400749283) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G021082P03LogValue.hi = N3.frac (1261602997139) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315400749283 : Int) * (549755813888 : Int) = (315400749283 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) = N3.frac (315400749283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1261602997139 : Int) * (2199023255552 : Int) = (1261602997139 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) = N3.frac (1261602997139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P03AtanValue.lo = N3.frac (1616928799829) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082P03AtanValue.hi = N3.frac (1616928799831) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315400749283 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-234355064605 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) - (1 : Rat)) = N3.frac (-234355064605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138275285950304610964668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2220853519046059460199 : Int) * (-234355064605 : Int) * (138275285950304610964668940288000 : Int) = (-104093653986856172553121614231279 : Int) * 1257606399579386661250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) - (1 : Rat))) = N3.frac (-104093653986856172553121614231279) (138275285950304610964668940288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1616928799829 : Int) * (8642205371894038185291808768 : Int) = (2256581226436466199676328125 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.lo) = N3.frac (2256581226436466199676328125) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138275285950304610964668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138275285950304610964668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-104093653986856172553121614231279 : Int) * 8642205371894038185291808768 + (2256581226436466199676328125 : Int) * 138275285950304610964668940288000) * (138275285950304610964668940288000 : Int) = (-67988354363872713358300364231279 : Int) * 138275285950304610964668940288000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.lo)) = N3.frac (-67988354363872713358300364231279) (138275285950304610964668940288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1261602997139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937420258413 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) - (1 : Rat)) = N3.frac (-937420258413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257606399579386661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2765505719006092219293378805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2220853519046059460199 : Int) * (-937420258413 : Int) * (2765505719006092219293378805760000 : Int) = (-2081873079721577476429109868404187 : Int) * 1257606399579386661250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2081873079721577476429109868404187) (2765505719006092219293378805760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1616928799831 : Int) * (8642205371894038185291808768 : Int) = (2256581226439257393978359375 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.hi) = N3.frac (2256581226439257393978359375) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2765505719006092219293378805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2765505719006092219293378805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2081873079721577476429109868404187 : Int) * 8642205371894038185291808768 + (2256581226439257393978359375 : Int) * 2765505719006092219293378805760000) * (2765505719006092219293378805760000 : Int) = (-1359767087261015110356034868404187 : Int) * 2765505719006092219293378805760000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.hi)) = N3.frac (-1359767087261015110356034868404187) (2765505719006092219293378805760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138275285950304610964668940288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-540617115074 : Int) * 138275285950304610964668940288000 ≤ (-67988354363872713358300364231279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52883239384537643324070476906496 rfl
  have hInt80 : (-67988354363872713358300364231279 : Int) * 1099511627776 < ((-540617115074 : Int)+1) * 138275285950304610964668940288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85392046565766967640598463381503 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.lo))) = N3.frac (-540617115074) 1099511627776 := root129_rdn_cert (-540617115074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2765505719006092219293378805760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-540617115067 : Int)-1) * 2765505719006092219293378805760000 < (-1359767087261015110356034868404187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2539674537051886419964741327781887 rfl
  have hInt84 : (-1359767087261015110356034868404187 : Int) * 1099511627776 ≤ (-540617115067 : Int) * 2765505719006092219293378805760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225831181954205799328637477978112 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.hi))) = N3.frac (-540617115067) 1099511627776 := root129_rup_cert (-540617115067 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P03.g.lo = N3.frac (-270308557537) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-540617115074 : Int) * 549755813888 = (-270308557537 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.lo))) = q11EdgeS002G021082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P03.g.hi = N3.frac (-540617115067) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-540617115067 : Int) * 1099511627776 = (-540617115067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P03AtanValue.hi))) = q11EdgeS002G021082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P03.l.lo = N3.frac (315400749283) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315400749283 : Int) * 549755813888 = (315400749283 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.lo) = q11EdgeS002G021082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P03.l.hi = N3.frac (1261602997139) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1261602997139 : Int) * 2199023255552 = (1261602997139 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P03LogValue.hi) = q11EdgeS002G021082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P03.a.lo = N3.frac (1616928799829) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1616928799829 : Int) * 1099511627776 = (1616928799829 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082P03AtanValue.lo = q11EdgeS002G021082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P03.a.hi = N3.frac (1616928799831) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1616928799831 : Int) * 1099511627776 = (1616928799831 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082P03AtanValue.hi = q11EdgeS002G021082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P03_exact : edge (q11EdgeS002G021082X - pinnedEdge 3) q11EdgeS002G021082Y = q11EdgeS002G021082P03 := by
  rw [q11EdgeS002G021082P03U_exact]
  exact q11EdgeS002G021082P03AtU_exact

end Li2Lean.P0.Q11Data
end
