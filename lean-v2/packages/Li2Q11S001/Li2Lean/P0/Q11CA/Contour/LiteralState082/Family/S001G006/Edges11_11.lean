/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082F02U : Rat := ((24546957363566774582261 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082F02LogArgument : Rat := ((602720019184117302471329539702583131055872121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082F02AtanArgument : Rat := ((24546957363566774582261 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082F02U_exact : q11EdgeS001G006082X + frequencyEdge 2 = q11EdgeS001G006082F02U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 2 + (5 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (24546957363566774582261 : Int) * 5006365377294567445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G006082X + frequencyEdge 2) = N3.frac (24546957363566774582261) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082F02U = N3.frac (24546957363566774582261) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24546957363566774582261 : Int) * 5006365377294567445000 = (24546957363566774582261 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X + frequencyEdge 2) = q11EdgeS001G006082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082F02LogArgument_exact : q11EdgeS001G006082F02U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082F02LogArgument := by
  have hBridge1 : q11EdgeS001G006082F02U = N3.frac (24546957363566774582261) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24546957363566774582261 : Int) * (24546957363566774582261 : Int) * (25063694290973776644765473509653828025000000 : Int) = (602553115808765096779707039702583131055872121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082F02U * q11EdgeS001G006082F02U) = N3.frac (602553115808765096779707039702583131055872121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02U ^ 2) = (q11EdgeS001G006082F02U * q11EdgeS001G006082F02U) := pow_two q11EdgeS001G006082F02U
  have hBridge8 : (q11EdgeS001G006082F02U ^ 2) = N3.frac (602553115808765096779707039702583131055872121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((602553115808765096779707039702583131055872121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (602720019184117302471329539702583131055872121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082F02U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (602720019184117302471329539702583131055872121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082F02LogArgument = N3.frac (602720019184117302471329539702583131055872121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602720019184117302471329539702583131055872121 : Int) * 25063694290973776644765473509653828025000000 = (602720019184117302471329539702583131055872121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082F02U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082F02AtanArgument_exact : q11EdgeS001G006082F02U / q11EdgeS001G006082Y = q11EdgeS001G006082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G006082F02U = N3.frac (24546957363566774582261) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24546957363566774582261 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (24546957363566774582261 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082F02U / q11EdgeS001G006082Y) = N3.frac (24546957363566774582261) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082F02AtanArgument = N3.frac (24546957363566774582261) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24546957363566774582261 : Int) * 408538095350000000000 = (24546957363566774582261 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082F02U / q11EdgeS001G006082Y) = q11EdgeS001G006082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082F02LogK : Int := 5
def q11EdgeS001G006082F02LogDown : Rat := ((413133473619 : Rat) / 549755813888)
def q11EdgeS001G006082F02LogUp : Rat := ((826266947239 : Rat) / 1099511627776)
def q11EdgeS001G006082F02LogY : Rat := ((-136622340269 : Rat) / 962889287507)
theorem q11EdgeS001G006082F02LogK_exact : logRed q11EdgeS001G006082F02LogArgument = q11EdgeS001G006082F02LogK := by
  have hBridge1 : q11EdgeS001G006082F02LogArgument = N3.frac (602720019184117302471329539702583131055872121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6350664507403411650951514821644492967454281 : Int) * 602720019184117302471329539702583131055872121 + (-152717815230955088672937063902191882997075906 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082F02LogArgument.num = (602720019184117302471329539702583131055872121 : Int) ∧ q11EdgeS001G006082F02LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (6350664507403411650951514821644492967454281) (-152717815230955088672937063902191882997075906) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602720019184117302471329539702583131055872121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602720019184117302471329539702583131055872121 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602720019184117302471329539702583131055872121 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401019108655580426316247576154461248400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602720019184117302471329539702583131055872121 : Int) * 1 * (401019108655580426316247576154461248400000000 : Int) = (602720019184117302471329539702583131055872121 : Int) * 25063694290973776644765473509653828025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082F02LogArgument / pow2z (4 : Int)) = N3.frac (602720019184117302471329539702583131055872121) (401019108655580426316247576154461248400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (401019108655580426316247576154461248400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401019108655580426316247576154461248399999999 rfl
  have hInt41 : (4 : Int) * 401019108655580426316247576154461248400000000 < (602720019184117302471329539702583131055872121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204083622930030202148998314489904399567616362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G006082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602720019184117302471329539702583131055872121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G006082F02LogDown_exact : rdn (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK) = q11EdgeS001G006082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogArgument = N3.frac (602720019184117302471329539702583131055872121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802038217311160852632495152308922496800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602720019184117302471329539702583131055872121 : Int) * 1 * (802038217311160852632495152308922496800000000 : Int) = (602720019184117302471329539702583131055872121 : Int) * 25063694290973776644765473509653828025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK) = N3.frac (602720019184117302471329539702583131055872121) (802038217311160852632495152308922496800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802038217311160852632495152308922496800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826266947238 : Int) * 802038217311160852632495152308922496800000000 ≤ (602720019184117302471329539702583131055872121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410240235352724352172758799123869525607632896 rfl
  have hInt18 : (602720019184117302471329539702583131055872121 : Int) * 1099511627776 < ((826266947238 : Int)+1) * 802038217311160852632495152308922496800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391797981958436500459736353185052971192367103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK)) = N3.frac (826266947238) 1099511627776 := root129_rdn_cert (826266947238 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F02LogDown = N3.frac (413133473619) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826266947238 : Int) * 549755813888 = (413133473619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK)) = q11EdgeS001G006082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F02LogUp_exact : rup (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK) = q11EdgeS001G006082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogArgument = N3.frac (602720019184117302471329539702583131055872121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802038217311160852632495152308922496800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602720019184117302471329539702583131055872121 : Int) * 1 * (802038217311160852632495152308922496800000000 : Int) = (602720019184117302471329539702583131055872121 : Int) * 25063694290973776644765473509653828025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK) = N3.frac (602720019184117302471329539702583131055872121) (802038217311160852632495152308922496800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802038217311160852632495152308922496800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826266947239 : Int)-1) * 802038217311160852632495152308922496800000000 < (602720019184117302471329539702583131055872121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410240235352724352172758799123869525607632895 rfl
  have hInt18 : (602720019184117302471329539702583131055872121 : Int) * 1099511627776 ≤ (826266947239 : Int) * 802038217311160852632495152308922496800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391797981958436500459736353185052971192367104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK)) = N3.frac (826266947239) 1099511627776 := root129_rup_cert (826266947239 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F02LogUp = N3.frac (826266947239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826266947239 : Int) * 1099511627776 = (826266947239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082F02LogArgument / pow2z q11EdgeS001G006082F02LogK)) = q11EdgeS001G006082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F02LogY_exact : logCoordinate q11EdgeS001G006082F02LogDown = q11EdgeS001G006082F02LogY := by
  have hBridge1 : q11EdgeS001G006082F02LogDown = N3.frac (413133473619) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413133473619 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136622340269 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082F02LogDown - (1 : Rat)) = N3.frac (-136622340269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413133473619 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962889287507 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082F02LogDown + (1 : Rat)) = N3.frac (962889287507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136622340269 : Int) * 549755813888 * (962889287507 : Int) = (-136622340269 : Int) * 549755813888 * (962889287507 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082F02LogDown - (1 : Rat)) / (q11EdgeS001G006082F02LogDown + (1 : Rat))) = N3.frac (-136622340269) (962889287507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082F02LogDown = ((q11EdgeS001G006082F02LogDown - (1 : Rat)) / (q11EdgeS001G006082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082F02LogDown = N3.frac (-136622340269) (962889287507) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt23 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136622340269 : Int) * 962889287507 = (-136622340269 : Int) * 962889287507 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082F02LogDown = q11EdgeS001G006082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082F02LogH0 : Rat := ((341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516 : Rat) / 339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255)
def q11EdgeS001G006082F02LogH1 : Rat := ((123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901 : Rat) / 365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495)
def q11EdgeS001G006082F02LogH2 : Rat := ((80055659034251115363579425684308758931860194040887346874472848887204489376 : Rat) / 394514826401179607132390754473090504886223789038693482189518727330101611255)
def q11EdgeS001G006082F02LogH3 : Rat := ((12350953736498647158499300358689345311755264280425 : Rat) / 85102166197571046598636656336451714894293955287699)
def q11EdgeS001G006082F02LogH4 : Rat := ((10366704554698324939956788 : Rat) / 91788422219578072521229851)
def q11EdgeS001G006082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F02LogP1 : Rat := ((18665663860578418992361 : Rat) / 927155779995738106275049)
def q11EdgeS001G006082F02LogP2 : Rat := ((348407007356103248563635236077643914576354321 : Rat) / 859617840379505521198350064004562776710039952401)
def q11EdgeS001G006082F02LogP3 : Rat := ((6503248085979095787269271892014702784095969207072757486549728341881 : Rat) / 796999649295312337641193443379980817951967250583219155938421671373942649)
def q11EdgeS001G006082F02LogP4 : Rat := ((121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041 : Rat) / 738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801)
def q11EdgeS001G006082F02LogP5 : Rat := ((2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801 : Rat) / 685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249)
def q11EdgeS001G006082F02LogP6 : Rat := ((42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161 : Rat) / 635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201)
theorem q11EdgeS001G006082F02LogH6_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 6 0 = q11EdgeS001G006082F02LogH6 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082F02LogH5_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 5 1 = q11EdgeS001G006082F02LogH5 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18665663860578418992361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927155779995738106275049 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH6)) = q11EdgeS001G006082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 5 0 q11EdgeS001G006082F02LogH6 q11EdgeS001G006082F02LogH5 q11EdgeS001G006082F02LogH6_exact hBridge32
theorem q11EdgeS001G006082F02LogH4_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 4 2 = q11EdgeS001G006082F02LogH4 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH4 = N3.frac (10366704554698324939956788) (91788422219578072521229851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10198713579953119169025539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18665663860578418992361 : Int) * (1 : Int) * (10198713579953119169025539 : Int) = (18665663860578418992361 : Int) * 927155779995738106275049 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH5) = N3.frac (18665663860578418992361) (10198713579953119169025539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10198713579953119169025539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91788422219578072521229851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10198713579953119169025539 + (18665663860578418992361 : Int) * 9) * (91788422219578072521229851 : Int) = (10366704554698324939956788 : Int) * 9 * 10198713579953119169025539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH5)) = N3.frac (10366704554698324939956788) (91788422219578072521229851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91788422219578072521229851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91788422219578072521229851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10366704554698324939956788 : Int) * 91788422219578072521229851 = (10366704554698324939956788 : Int) * 91788422219578072521229851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH5)) = q11EdgeS001G006082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 4 1 q11EdgeS001G006082F02LogH5 q11EdgeS001G006082F02LogH4 q11EdgeS001G006082F02LogH5_exact hBridge32
theorem q11EdgeS001G006082F02LogH3_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 3 3 = q11EdgeS001G006082F02LogH3 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH3 = N3.frac (12350953736498647158499300358689345311755264280425) (85102166197571046598636656336451714894293955287699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F02LogH4 = N3.frac (10366704554698324939956788) (91788422219578072521229851) := rfl
  have hInt19 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91788422219578072521229851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85102166197571046598636656336451714894293955287699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18665663860578418992361 : Int) * (10366704554698324939956788 : Int) * (85102166197571046598636656336451714894293955287699 : Int) = (193501422559926215836920882053386041141842096468 : Int) * 927155779995738106275049 * 91788422219578072521229851 := rfl
  have hBridge23 : ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH4) = N3.frac (193501422559926215836920882053386041141842096468) (85102166197571046598636656336451714894293955287699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85102166197571046598636656336451714894293955287699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85102166197571046598636656336451714894293955287699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85102166197571046598636656336451714894293955287699 + (193501422559926215836920882053386041141842096468 : Int) * 7) * (85102166197571046598636656336451714894293955287699 : Int) = (12350953736498647158499300358689345311755264280425 : Int) * 7 * 85102166197571046598636656336451714894293955287699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH4)) = N3.frac (12350953736498647158499300358689345311755264280425) (85102166197571046598636656336451714894293955287699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85102166197571046598636656336451714894293955287699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85102166197571046598636656336451714894293955287699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12350953736498647158499300358689345311755264280425 : Int) * 85102166197571046598636656336451714894293955287699 = (12350953736498647158499300358689345311755264280425 : Int) * 85102166197571046598636656336451714894293955287699 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH4)) = q11EdgeS001G006082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 3 2 q11EdgeS001G006082F02LogH4 q11EdgeS001G006082F02LogH3 q11EdgeS001G006082F02LogH4_exact hBridge32
theorem q11EdgeS001G006082F02LogH2_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 2 4 = q11EdgeS001G006082F02LogH2 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH2 = N3.frac (80055659034251115363579425684308758931860194040887346874472848887204489376) (394514826401179607132390754473090504886223789038693482189518727330101611255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F02LogH3 = N3.frac (12350953736498647158499300358689345311755264280425) (85102166197571046598636656336451714894293955287699) := rfl
  have hInt19 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85102166197571046598636656336451714894293955287699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78902965280235921426478150894618100977244757807738696437903745466020322251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18665663860578418992361 : Int) * (12350953736498647158499300358689345311755264280425 : Int) * (78902965280235921426478150894618100977244757807738696437903745466020322251 : Int) = (230538750803038787420254957938131590923087246629730087313820684236833425 : Int) * 927155779995738106275049 * 85102166197571046598636656336451714894293955287699 := rfl
  have hBridge23 : ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH3) = N3.frac (230538750803038787420254957938131590923087246629730087313820684236833425) (78902965280235921426478150894618100977244757807738696437903745466020322251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78902965280235921426478150894618100977244757807738696437903745466020322251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394514826401179607132390754473090504886223789038693482189518727330101611255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78902965280235921426478150894618100977244757807738696437903745466020322251 + (230538750803038787420254957938131590923087246629730087313820684236833425 : Int) * 5) * (394514826401179607132390754473090504886223789038693482189518727330101611255 : Int) = (80055659034251115363579425684308758931860194040887346874472848887204489376 : Int) * 5 * 78902965280235921426478150894618100977244757807738696437903745466020322251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH3)) = N3.frac (80055659034251115363579425684308758931860194040887346874472848887204489376) (394514826401179607132390754473090504886223789038693482189518727330101611255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394514826401179607132390754473090504886223789038693482189518727330101611255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394514826401179607132390754473090504886223789038693482189518727330101611255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80055659034251115363579425684308758931860194040887346874472848887204489376 : Int) * 394514826401179607132390754473090504886223789038693482189518727330101611255 = (80055659034251115363579425684308758931860194040887346874472848887204489376 : Int) * 394514826401179607132390754473090504886223789038693482189518727330101611255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH3)) = q11EdgeS001G006082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 2 3 q11EdgeS001G006082F02LogH3 q11EdgeS001G006082F02LogH2 q11EdgeS001G006082F02LogH3_exact hBridge32
theorem q11EdgeS001G006082F02LogH1_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 1 5 = q11EdgeS001G006082F02LogH1 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH1 = N3.frac (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901) (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F02LogH2 = N3.frac (80055659034251115363579425684308758931860194040887346874472848887204489376) (394514826401179607132390754473090504886223789038693482189518727330101611255) := rfl
  have hInt19 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394514826401179607132390754473090504886223789038693482189518727330101611255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18665663860578418992361 : Int) * (80055659034251115363579425684308758931860194040887346874472848887204489376 : Int) * (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) = (1494292021670409259838042562769999748238383981711751344982587808038581321781746992251021449656736 : Int) * 927155779995738106275049 * 394514826401179607132390754473090504886223789038693482189518727330101611255 := rfl
  have hBridge23 : ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH2) = N3.frac (1494292021670409259838042562769999748238383981711751344982587808038581321781746992251021449656736) (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 + (1494292021670409259838042562769999748238383981711751344982587808038581321781746992251021449656736 : Int) * 3) * (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) = (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901 : Int) * 3 * 365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH2)) = N3.frac (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901) (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901 : Int) * 365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 = (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901 : Int) * 365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH2)) = q11EdgeS001G006082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 1 4 q11EdgeS001G006082F02LogH2 q11EdgeS001G006082F02LogH1 q11EdgeS001G006082F02LogH2_exact hBridge32
theorem q11EdgeS001G006082F02LogH0_exact : hsum (q11EdgeS001G006082F02LogY ^ 2) 0 6 = q11EdgeS001G006082F02LogH0 := by
  have hBridge1 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt2 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge6 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge8 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F02LogH0 = N3.frac (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516) (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F02LogH1 = N3.frac (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901) (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495) := rfl
  have hInt19 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18665663860578418992361 : Int) * (123419859218960039695800040147618290571036129122899354041525600106061469227860228411257388484348901 : Int) * (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) = (2303713605901018630340827545797117011572696555449747996249242664260040763669506680346458375416078259582551276335577745261 : Int) * 927155779995738106275049 * 365776701591868891307885992754544872468393235423562808089629036894068663718235444257019101104076495 := rfl
  have hBridge23 : ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH1) = N3.frac (2303713605901018630340827545797117011572696555449747996249242664260040763669506680346458375416078259582551276335577745261) (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 + (2303713605901018630340827545797117011572696555449747996249242664260040763669506680346458375416078259582551276335577745261 : Int) * 1) * (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) = (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516 : Int) * 1 * 339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH1)) = N3.frac (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516) (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516 : Int) * 339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 = (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516 : Int) * 339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F02LogY ^ 2) * q11EdgeS001G006082F02LogH1)) = q11EdgeS001G006082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 0 5 q11EdgeS001G006082F02LogH1 q11EdgeS001G006082F02LogH0 q11EdgeS001G006082F02LogH1_exact hBridge32
theorem q11EdgeS001G006082F02LogP0_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F02LogP0 := by
  have hBridge1 : q11EdgeS001G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082F02LogP1_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F02LogP1 := by
  have hBridge1 : q11EdgeS001G006082F02LogP1 = N3.frac (18665663860578418992361) (927155779995738106275049) := rfl
  have hBridge2 : q11EdgeS001G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt4 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge8 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge10 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18665663860578418992361 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 1 * 927155779995738106275049 := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogP0 * (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18665663860578418992361 : Int) * 927155779995738106275049 = (18665663860578418992361 : Int) * 927155779995738106275049 := rfl
  have hBridge19 : (q11EdgeS001G006082F02LogP0 * (q11EdgeS001G006082F02LogY ^ 2)) = q11EdgeS001G006082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 0 q11EdgeS001G006082F02LogP0 q11EdgeS001G006082F02LogP1 q11EdgeS001G006082F02LogP0_exact hBridge19
theorem q11EdgeS001G006082F02LogP2_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F02LogP2 := by
  have hBridge1 : q11EdgeS001G006082F02LogP2 = N3.frac (348407007356103248563635236077643914576354321) (859617840379505521198350064004562776710039952401) := rfl
  have hBridge2 : q11EdgeS001G006082F02LogP1 = N3.frac (18665663860578418992361) (927155779995738106275049) := rfl
  have hBridge3 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt4 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge8 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge10 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge9.trans hBridge8
  have hInt11 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859617840379505521198350064004562776710039952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18665663860578418992361 : Int) * (18665663860578418992361 : Int) * (859617840379505521198350064004562776710039952401 : Int) = (348407007356103248563635236077643914576354321 : Int) * 927155779995738106275049 * 927155779995738106275049 := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogP1 * (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (348407007356103248563635236077643914576354321) (859617840379505521198350064004562776710039952401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859617840379505521198350064004562776710039952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859617840379505521198350064004562776710039952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348407007356103248563635236077643914576354321 : Int) * 859617840379505521198350064004562776710039952401 = (348407007356103248563635236077643914576354321 : Int) * 859617840379505521198350064004562776710039952401 := rfl
  have hBridge19 : (q11EdgeS001G006082F02LogP1 * (q11EdgeS001G006082F02LogY ^ 2)) = q11EdgeS001G006082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 1 q11EdgeS001G006082F02LogP1 q11EdgeS001G006082F02LogP2 q11EdgeS001G006082F02LogP1_exact hBridge19
theorem q11EdgeS001G006082F02LogP3_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F02LogP3 := by
  have hBridge1 : q11EdgeS001G006082F02LogP3 = N3.frac (6503248085979095787269271892014702784095969207072757486549728341881) (796999649295312337641193443379980817951967250583219155938421671373942649) := rfl
  have hBridge2 : q11EdgeS001G006082F02LogP2 = N3.frac (348407007356103248563635236077643914576354321) (859617840379505521198350064004562776710039952401) := rfl
  have hBridge3 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt4 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge8 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge10 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge9.trans hBridge8
  have hInt11 : (859617840379505521198350064004562776710039952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796999649295312337641193443379980817951967250583219155938421671373942649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (348407007356103248563635236077643914576354321 : Int) * (18665663860578418992361 : Int) * (796999649295312337641193443379980817951967250583219155938421671373942649 : Int) = (6503248085979095787269271892014702784095969207072757486549728341881 : Int) * 859617840379505521198350064004562776710039952401 * 927155779995738106275049 := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogP2 * (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (6503248085979095787269271892014702784095969207072757486549728341881) (796999649295312337641193443379980817951967250583219155938421671373942649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796999649295312337641193443379980817951967250583219155938421671373942649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796999649295312337641193443379980817951967250583219155938421671373942649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6503248085979095787269271892014702784095969207072757486549728341881 : Int) * 796999649295312337641193443379980817951967250583219155938421671373942649 = (6503248085979095787269271892014702784095969207072757486549728341881 : Int) * 796999649295312337641193443379980817951967250583219155938421671373942649 := rfl
  have hBridge19 : (q11EdgeS001G006082F02LogP2 * (q11EdgeS001G006082F02LogY ^ 2)) = q11EdgeS001G006082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 2 q11EdgeS001G006082F02LogP2 q11EdgeS001G006082F02LogP3 q11EdgeS001G006082F02LogP2_exact hBridge19
theorem q11EdgeS001G006082F02LogP4_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F02LogP4 := by
  have hBridge1 : q11EdgeS001G006082F02LogP4 = N3.frac (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041) (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801) := rfl
  have hBridge2 : q11EdgeS001G006082F02LogP3 = N3.frac (6503248085979095787269271892014702784095969207072757486549728341881) (796999649295312337641193443379980817951967250583219155938421671373942649) := rfl
  have hBridge3 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt4 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge8 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge10 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge9.trans hBridge8
  have hInt11 : (796999649295312337641193443379980817951967250583219155938421671373942649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6503248085979095787269271892014702784095969207072757486549728341881 : Int) * (18665663860578418992361 : Int) * (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 : Int) = (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041 : Int) * 796999649295312337641193443379980817951967250583219155938421671373942649 * 927155779995738106275049 := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogP3 * (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041) (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041 : Int) * 738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 = (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041 : Int) * 738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 := rfl
  have hBridge19 : (q11EdgeS001G006082F02LogP3 * (q11EdgeS001G006082F02LogY ^ 2)) = q11EdgeS001G006082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 3 q11EdgeS001G006082F02LogP3 q11EdgeS001G006082F02LogP4 q11EdgeS001G006082F02LogP3_exact hBridge19
theorem q11EdgeS001G006082F02LogP5_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F02LogP5 := by
  have hBridge1 : q11EdgeS001G006082F02LogP5 = N3.frac (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801) (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249) := rfl
  have hBridge2 : q11EdgeS001G006082F02LogP4 = N3.frac (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041) (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801) := rfl
  have hBridge3 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt4 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge8 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge10 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge9.trans hBridge8
  have hInt11 : (738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121387442774835783156875926920674852605298799586704517652312408943649718998689091335371041 : Int) * (18665663860578418992361 : Int) * (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 : Int) = (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801 : Int) * 738942831498725032945224227786959338319986334189015773918442498775896290339869584357614345664801 * 927155779995738106275049 := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogP4 * (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801) (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801 : Int) * 685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 = (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801 : Int) * 685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 := rfl
  have hBridge19 : (q11EdgeS001G006082F02LogP4 * (q11EdgeS001G006082F02LogY ^ 2)) = q11EdgeS001G006082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 4 q11EdgeS001G006082F02LogP4 q11EdgeS001G006082F02LogP5 q11EdgeS001G006082F02LogP4_exact hBridge19
theorem q11EdgeS001G006082F02LogP6_exact : (q11EdgeS001G006082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F02LogP6 := by
  have hBridge1 : q11EdgeS001G006082F02LogP6 = N3.frac (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161) (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201) := rfl
  have hBridge2 : q11EdgeS001G006082F02LogP5 = N3.frac (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801) (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249) := rfl
  have hBridge3 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hInt4 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge8 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge10 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge9.trans hBridge8
  have hInt11 : (685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2265777203730283197441194763128088152323707269769002578947764287402120417335748794407836921774406273453279617801 : Int) * (18665663860578418992361 : Int) * (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 : Int) = (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161 : Int) * 685115117310459681109193125824049727269841922610703046507468971377301403294783940684749478213372768573654726767663850249 * 927155779995738106275049 := rfl
  have hBridge15 : (q11EdgeS001G006082F02LogP5 * (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161) (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161 : Int) * 635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 = (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161 : Int) * 635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 := rfl
  have hBridge19 : (q11EdgeS001G006082F02LogP5 * (q11EdgeS001G006082F02LogY ^ 2)) = q11EdgeS001G006082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02LogY ^ 2) 5 q11EdgeS001G006082F02LogP5 q11EdgeS001G006082F02LogP6 q11EdgeS001G006082F02LogP5_exact hBridge19
def q11EdgeS001G006082F02LogPositive : QI := ⟨((3496482621741 : Rat) / 1099511627776), ((1748241310893 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082F02LogPositive_exact : logPos q11EdgeS001G006082F02LogArgument q11EdgeS001G006082F02LogK = q11EdgeS001G006082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082F02LogArgument q11EdgeS001G006082F02LogK q11EdgeS001G006082F02LogDown q11EdgeS001G006082F02LogUp q11EdgeS001G006082F02LogY q11EdgeS001G006082F02LogH0 q11EdgeS001G006082F02LogP6 q11EdgeS001G006082F02LogPositive
    q11EdgeS001G006082F02LogDown_exact q11EdgeS001G006082F02LogUp_exact q11EdgeS001G006082F02LogY_exact q11EdgeS001G006082F02LogH0_exact q11EdgeS001G006082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02LogDown = N3.frac (413133473619) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082F02LogUp = N3.frac (826266947239) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082F02LogY = N3.frac (-136622340269) (962889287507) := rfl
  have hBridge7 : q11EdgeS001G006082F02LogH0 = N3.frac (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516) (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255) := rfl
  have hBridge8 : q11EdgeS001G006082F02LogP6 = N3.frac (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161) (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413133473619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413133473618 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962889287507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962889287506 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136622340269 : Int) * 1 < (0 : Int) * 962889287507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136622340268 rfl
  have hBridge16 : q11EdgeS001G006082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082F02LogY) = N3.frac (136622340269) (962889287507) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136622340269) (962889287507))
  have hInt18 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136622340269 : Int) * (341435696674578560779391424828701732010144448247747756017446383496024235394587557319297450091035598703541641026329183618516 : Int) * (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) = (-46647743931057343892974313085687623068199604168345054735496752106457288896749894736990597706361510592667401335709796112333873640820804 : Int) * 962889287507 * 339131983068677542149050597282904614998571751692298008021197140831764194630918050638950991715619520443959089749993605873255 := rfl
  have hBridge22 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0) = N3.frac (-46647743931057343892974313085687623068199604168345054735496752106457288896749894736990597706361510592667401335709796112333873640820804) (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46647743931057343892974313085687623068199604168345054735496752106457288896749894736990597706361510592667401335709796112333873640820804 : Int) * (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) = (-93295487862114687785948626171375246136399208336690109470993504212914577793499789473981195412723021185334802671419592224667747281641608 : Int) * 1 * 326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) = N3.frac (-93295487862114687785948626171375246136399208336690109470993504212914577793499789473981195412723021185334802671419592224667747281641608) (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611635403150632187644826945951525570389620707565093722393772789489528451147557524778494996239035676220160911101231152681735458922990071673431178849822247907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136622340269 : Int) * (42292235667790772833139548182826320664163296631990003025783797556107388532004879456027060345422983835328522817312621392199233618618161 : Int) * (611635403150632187644826945951525570389620707565093722393772789489528451147557524778494996239035676220160911101231152681735458922990071673431178849822247907 : Int) = (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * 962889287507 * 635208440976850859978010701392998408947269255711252097197928401305578916141403714978504390344238974086365290757922774840747202205326062741137201 := rfl
  have hBridge32 : ((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) = N3.frac (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309) (611635403150632187644826945951525570389620707565093722393772789489528451147557524778494996239035676220160911101231152681735458922990071673431178849822247907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962889287507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136622340269 : Int) * (-136622340269 : Int) * (927155779995738106275049 : Int) = (18665663860578418992361 : Int) * 962889287507 * 962889287507 := rfl
  have hBridge37 : (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) = N3.frac (18665663860578418992361) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082F02LogY ^ 2) = (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogY) := pow_two q11EdgeS001G006082F02LogY
  have hBridge39 : (q11EdgeS001G006082F02LogY ^ 2) = N3.frac (18665663860578418992361) (927155779995738106275049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927155779995738106275049 - (18665663860578418992361 : Int) * 1) * (927155779995738106275049 : Int) = (908490116135159687282688 : Int) * 1 * 927155779995738106275049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2)) = N3.frac (908490116135159687282688) (927155779995738106275049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (611635403150632187644826945951525570389620707565093722393772789489528451147557524778494996239035676220160911101231152681735458922990071673431178849822247907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927155779995738106275049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (599321851224663990645243305675910899757497536606711333744570001895940672806318836818247420512435820470951658981966604124536807001025975147626260565730525184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908490116135159687282688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * 927155779995738106275049 * (599321851224663990645243305675910899757497536606711333744570001895940672806318836818247420512435820470951658981966604124536807001025975147626260565730525184 : Int) = (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * 611635403150632187644826945951525570389620707565093722393772789489528451147557524778494996239035676220160911101231152681735458922990071673431178849822247907 * (908490116135159687282688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))) = N3.frac (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309) (599321851224663990645243305675910899757497536606711333744570001895940672806318836818247420512435820470951658981966604124536807001025975147626260565730525184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (599321851224663990645243305675910899757497536606711333744570001895940672806318836818247420512435820470951658981966604124536807001025975147626260565730525184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * (299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 : Int) = (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * 1 * 599321851224663990645243305675910899757497536606711333744570001895940672806318836818247420512435820470951658981966604124536807001025975147626260565730525184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2)))) = N3.frac (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309) (299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G006082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G006082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826266947239 : Int) * 549755813888 - (413133473619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G006082F02LogUp - q11EdgeS001G006082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826266947238 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413133473619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826266947238 : Int) = (1 : Int) * 1099511627776 * (413133473619 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082F02LogUp - q11EdgeS001G006082F02LogDown) / q11EdgeS001G006082F02LogDown) = N3.frac (1) (826266947238) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-93295487862114687785948626171375246136399208336690109470993504212914577793499789473981195412723021185334802671419592224667747281641608 : Int) * 299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 - (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * 326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285) * (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 : Int) = (-4708779367136624291461651039327941400028014916025261346764832620076097143707261906056280388717390388333104540348437014647077541491263071469012252615398552123 : Int) * 326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 * 299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) = N3.frac (-4708779367136624291461651039327941400028014916025261346764832620076097143707261906056280388717390388333104540348437014647077541491263071469012252615398552123) (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4708779367136624291461651039327941400028014916025261346764832620076097143707261906056280388717390388333104540348437014647077541491263071469012252615398552123 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560) * (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 : Int) = (999664882730684618365128845426810498741401713753017958478507800322718977890985979564269210916091959977989212178728406239151418236670041714673095808523116515763635782900977 : Int) * 16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogK : Rat) * L2.lo)) = N3.frac (999664882730684618365128845426810498741401713753017958478507800322718977890985979564269210916091959977989212178728406239151418236670041714673095808523116515763635782900977) (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1831261212075362193638243434009727749259020250742729075330630561348707611352640890277978229343553895883463402444897957047195799169801590728858018395287715840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-93295487862114687785948626171375246136399208336690109470993504212914577793499789473981195412723021185334802671419592224667747281641608 : Int) * 299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 + (5778064212141649409507672511395018203908623986636519863994973570137514255124559037809656661384175574283540107748015483993412197683874565725025309 : Int) * 326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285) * (1831261212075362193638243434009727749259020250742729075330630561348707611352640890277978229343553895883463402444897957047195799169801590728858018395287715840 : Int) = (-523197707389004136458452178253566380419395879288368078692757270559627783443570593110286543839814239508982803019694178088310648694665303302642894487293974237 : Int) * 326546553547834906008631291214228814847416899809613750443045885888682962721998356613044866514943939603384788251627609917104277496925285 * 299660925612331995322621652837955449878748768303355666872285000947970336403159418409123710256217910235475829490983302062268403500512987573813130282865262592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) = N3.frac (-523197707389004136458452178253566380419395879288368078692757270559627783443570593110286543839814239508982803019694178088310648694665303302642894487293974237) (1831261212075362193638243434009727749259020250742729075330630561348707611352640890277978229343553895883463402444897957047195799169801590728858018395287715840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1831261212075362193638243434009727749259020250742729075330630561348707611352640890277978229343553895883463402444897957047195799169801590728858018395287715840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826266947238 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-523197707389004136458452178253566380419395879288368078692757270559627783443570593110286543839814239508982803019694178088310648694665303302642894487293974237 : Int) * 826266947238 + (1 : Int) * 1831261212075362193638243434009727749259020250742729075330630561348707611352640890277978229343553895883463402444897957047195799169801590728858018395287715840) * (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 : Int) = (-4708779366481090465201846120649538415212964835165012337536006550634235294149195018399286520067038939173202635662652944996472274115246636136287343333123395013 : Int) * 1831261212075362193638243434009727749259020250742729075330630561348707611352640890277978229343553895883463402444897957047195799169801590728858018395287715840 * 826266947238 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogUp - q11EdgeS001G006082F02LogDown) / q11EdgeS001G006082F02LogDown)) = N3.frac (-4708779366481090465201846120649538415212964835165012337536006550634235294149195018399286520067038939173202635662652944996472274115246636136287343333123395013) (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4708779366481090465201846120649538415212964835165012337536006550634235294149195018399286520067038939173202635662652944996472274115246636136287343333123395013 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560) * (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 : Int) = (999664882743187933839490487753581172179069007976625722874135432096196239585854930654465547875191162882164225244185635757381114901213896302225142016807804105271665927168783 : Int) * 16481350908678259742744190906087549743331182256684561677975675052138368502173768012501804064091985062951170622004081613424762192528214316559722165557589442560 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogUp - q11EdgeS001G006082F02LogDown) / q11EdgeS001G006082F02LogDown)) + ((q11EdgeS001G006082F02LogK : Rat) * L2.hi)) = N3.frac (999664882743187933839490487753581172179069007976625722874135432096196239585854930654465547875191162882164225244185635757381114901213896302225142016807804105271665927168783) (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496482621741 : Int) * 314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 ≤ (999664882730684618365128845426810498741401713753017958478507800322718977890985979564269210916091959977989212178728406239151418236670041714673095808523116515763635782900977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298178068646675361212025604945255299365658240634149667430760957807451891828163048816560749642682447083922609178758805344676508808855277647764994846485543325453368690737152 rfl
  have hInt115 : (999664882730684618365128845426810498741401713753017958478507800322718977890985979564269210916091959977989212178728406239151418236670041714673095808523116515763635782900977 : Int) * 1099511627776 < ((3496482621741 : Int)+1) * 314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16178752579029971405623299971270536498049917032715904124866389225826926343791449712907864250673591256668261144500197596927384328661017147456756663325656674546631309262847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogK : Rat) * L2.lo))) = N3.frac (3496482621741) 1099511627776 := root129_rdn_cert (3496482621741 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496482621786 : Int)-1) * 314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 < (999664882743187933839490487753581172179069007976625722874135432096196239585854930654465547875191162882164225244185635757381114901213896302225142016807804105271665927168783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214018684527859675239797041527410865478994461280898787403079398191676932445669358851696258168591922084870380251332721409436592854933740248673516770392666272624859422916607 rfl
  have hInt119 : (999664882743187933839490487753581172179069007976625722874135432096196239585854930654465547875191162882164225244185635757381114901213896302225142016807804105271665927168783 : Int) * 1099511627776 ≤ (3496482621786 : Int) * 314356821225705332617648904916525835863708157666865571555627347033278818171954498529468613893356038340590870323259002941603893137516294795221751509811200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100338136697845657377851863389114970384713696385966784152547948841601885726285139677772355724764116255720490071926281532167300282582554546548234739418533727375140577083392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogUp - q11EdgeS001G006082F02LogDown) / q11EdgeS001G006082F02LogDown)) + ((q11EdgeS001G006082F02LogK : Rat) * L2.hi))) = N3.frac (3496482621786) 1099511627776 := root129_rup_cert (3496482621786 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082F02LogPositive.lo = N3.frac (3496482621741) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082F02LogPositive.hi = N3.frac (1748241310893) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496482621741 : Int) * 1099511627776 = (3496482621741 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogK : Rat) * L2.lo))) = q11EdgeS001G006082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496482621786 : Int) * 549755813888 = (1748241310893 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082F02LogY * q11EdgeS001G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F02LogY) * q11EdgeS001G006082F02LogP6) / ((1 : Rat) - (q11EdgeS001G006082F02LogY ^ 2))))) + ((q11EdgeS001G006082F02LogUp - q11EdgeS001G006082F02LogDown) / q11EdgeS001G006082F02LogDown)) + ((q11EdgeS001G006082F02LogK : Rat) * L2.hi))) = q11EdgeS001G006082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082F02LogValue : QI := ⟨((3496482621741 : Rat) / 1099511627776), ((1748241310893 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082F02LogValue_exact : logI q11EdgeS001G006082F02LogArgument = q11EdgeS001G006082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082F02LogArgument q11EdgeS001G006082F02LogK q11EdgeS001G006082F02LogPositive q11EdgeS001G006082F02LogValue q11EdgeS001G006082F02LogK_exact q11EdgeS001G006082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02LogArgument = N3.frac (602720019184117302471329539702583131055872121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (602720019184117302471329539702583131055872121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602720019184117302471329539702583131055872120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F02LogPositive.lo = N3.frac (3496482621741) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082F02LogPositive.hi = N3.frac (1748241310893) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G006082F02LogValue.lo = N3.frac (3496482621741) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082F02LogValue.hi = N3.frac (1748241310893) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496482621741 : Int) * 1099511627776 = (3496482621741 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082F02LogPositive.lo = q11EdgeS001G006082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748241310893 : Int) * 549755813888 = (1748241310893 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G006082F02LogPositive.hi = q11EdgeS001G006082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082F02AtanMagnitude : Rat := ((24546957363566774582261 : Rat) / 408538095350000000000)
def q11EdgeS001G006082F02AtanReduced : Rat := ((408538095350000000000 : Rat) / 24546957363566774582261)
def q11EdgeS001G006082F02AtanRatio : Rat := ((408538095350000000000 : Rat) / 24546957363566774582261)
def q11EdgeS001G006082F02AtanDown : Rat := ((18299310157 : Rat) / 1099511627776)
def q11EdgeS001G006082F02AtanUp : Rat := ((9149655079 : Rat) / 549755813888)
def q11EdgeS001G006082F02AtanIndex : Nat := 0
theorem q11EdgeS001G006082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082F02AtanArgument = q11EdgeS001G006082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082F02AtanArgument = N3.frac (24546957363566774582261) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (24546957363566774582261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24546957363566774582261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082F02AtanMagnitude = N3.frac (24546957363566774582261) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24546957363566774582261 : Int) * 408538095350000000000 = (24546957363566774582261 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082F02AtanArgument = q11EdgeS001G006082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082F02AtanMagnitude = q11EdgeS001G006082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G006082F02AtanMagnitude = N3.frac (24546957363566774582261) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (24546957363566774582261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24138419268216774582260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (24546957363566774582261 : Int) = (408538095350000000000 : Int) * 1 * (24546957363566774582261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082F02AtanMagnitude) = N3.frac (408538095350000000000) (24546957363566774582261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082F02AtanReduced = N3.frac (408538095350000000000) (24546957363566774582261) := rfl
  have hInt14 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 24546957363566774582261 = (408538095350000000000 : Int) * 24546957363566774582261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082F02AtanMagnitude) = q11EdgeS001G006082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082F02AtanIndex_exact : atIdx q11EdgeS001G006082F02AtanReduced = q11EdgeS001G006082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G006082F02AtanReduced = N3.frac (408538095350000000000) (24546957363566774582261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24546957363566774582261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24546957363566774582260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 24546957363566774582261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21278652600766774582260 rfl
  have hBridge13 : q11EdgeS001G006082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082F02AtanIndex]
theorem q11EdgeS001G006082F02AtanRatio_exact : (q11EdgeS001G006082F02AtanReduced - (q11EdgeS001G006082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082F02AtanReduced * ((q11EdgeS001G006082F02AtanIndex : Rat) / 4)) = q11EdgeS001G006082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G006082F02AtanReduced = N3.frac (408538095350000000000) (24546957363566774582261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 24546957363566774582261) * (24546957363566774582261 : Int) = (408538095350000000000 : Int) * 24546957363566774582261 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082F02AtanReduced - ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (24546957363566774582261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24546957363566774582261 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082F02AtanReduced * ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082F02AtanReduced * ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (24546957363566774582261 : Int) = (408538095350000000000 : Int) * 24546957363566774582261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F02AtanReduced - ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F02AtanReduced * ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (24546957363566774582261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082F02AtanRatio = N3.frac (408538095350000000000) (24546957363566774582261) := rfl
  have hInt35 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24546957363566774582261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 24546957363566774582261 = (408538095350000000000 : Int) * 24546957363566774582261 := rfl
  have hBridge38 : ((q11EdgeS001G006082F02AtanReduced - ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F02AtanReduced * ((q11EdgeS001G006082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082F02AtanDown_exact : rdn q11EdgeS001G006082F02AtanRatio = q11EdgeS001G006082F02AtanDown := by
  have hBridge1 : q11EdgeS001G006082F02AtanRatio = N3.frac (408538095350000000000) (24546957363566774582261) := rfl
  have hInt2 : 0 < (24546957363566774582261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18299310157 : Int) * 24546957363566774582261 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20221776580701850675023 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((18299310157 : Int)+1) * 24546957363566774582261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4325180782864923907237 rfl
  have hBridge5 : (rdn q11EdgeS001G006082F02AtanRatio) = N3.frac (18299310157) 1099511627776 := root129_rdn_cert (18299310157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18299310157 : Int) * 1099511627776 = (18299310157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082F02AtanRatio) = q11EdgeS001G006082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082F02AtanUp_exact : rup q11EdgeS001G006082F02AtanRatio = q11EdgeS001G006082F02AtanUp := by
  have hBridge1 : q11EdgeS001G006082F02AtanRatio = N3.frac (408538095350000000000) (24546957363566774582261) := rfl
  have hInt2 : 0 < (24546957363566774582261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18299310158 : Int)-1) * 24546957363566774582261 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20221776580701850675022 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (18299310158 : Int) * 24546957363566774582261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4325180782864923907238 rfl
  have hBridge5 : (rup q11EdgeS001G006082F02AtanRatio) = N3.frac (18299310158) 1099511627776 := root129_rup_cert (18299310158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F02AtanUp = N3.frac (9149655079) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18299310158 : Int) * 549755813888 = (9149655079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082F02AtanRatio) = q11EdgeS001G006082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082F02AtanH0 : Rat := ((8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G006082F02AtanH1 : Rat := ((2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G006082F02AtanH2 : Rat := ((1224182812406118989743996535058458412570345745704970163823698576612769973213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G006082F02AtanH3 : Rat := ((144657497508558642437593889517387036388514495365039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G006082F02AtanH4 : Rat := ((13295170232990922171486095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G006082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F02AtanP1 : Rat := ((334864752222083364649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G006082F02AtanP2 : Rat := ((112134402280757285702346924949820702893201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G006082F02AtanP3 : Rat := ((37549858835317208200324626397782108327532302538952246985851449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G006082F02AtanP4 : Rat := ((12574124174862704757576298326523306099609574550246590397844613371982406492012026401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G006082F02AtanP5 : Rat := ((4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G006082F02AtanP6 : Rat := ((1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G006082F02AtanH6_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 6 0 = q11EdgeS001G006082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082F02AtanH5_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 5 1 = q11EdgeS001G006082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-334864752222083364649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH6)) = q11EdgeS001G006082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F02AtanDown ^ 2) 5 0 q11EdgeS001G006082F02AtanH6 q11EdgeS001G006082F02AtanH5 q11EdgeS001G006082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60265cab633a7756 : q11EdgeS001G006082F02AtanH4 = N3.frac (13295170232990922171486095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanH4_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 4 2 = q11EdgeS001G006082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH4 = N3.frac (13295170232990922171486095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60265cab633a7756
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-334864752222083364649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-334864752222083364649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH5) = N3.frac (-334864752222083364649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-334864752222083364649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295170232990922171486095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH5)) = N3.frac (13295170232990922171486095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295170232990922171486095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295170232990922171486095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH5)) = q11EdgeS001G006082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F02AtanDown ^ 2) 4 1 q11EdgeS001G006082F02AtanH5 q11EdgeS001G006082F02AtanH4 q11EdgeS001G006082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bfd8ceef7b079675 : q11EdgeS001G006082F02AtanH3 = N3.frac (144657497508558642437593889517387036388514495365039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanH3_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 3 3 = q11EdgeS001G006082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH3 = N3.frac (144657497508558642437593889517387036388514495365039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bfd8ceef7b079675
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F02AtanH4 = N3.frac (13295170232990922171486095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60265cab633a7756
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-334864752222083364649 : Int) * (13295170232990922171486095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4452083885820923510129845932140365346118055655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH4) = N3.frac (-4452083885820923510129845932140365346118055655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4452083885820923510129845932140365346118055655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144657497508558642437593889517387036388514495365039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH4)) = N3.frac (144657497508558642437593889517387036388514495365039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144657497508558642437593889517387036388514495365039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144657497508558642437593889517387036388514495365039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH4)) = q11EdgeS001G006082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F02AtanDown ^ 2) 3 2 q11EdgeS001G006082F02AtanH4 q11EdgeS001G006082F02AtanH3 q11EdgeS001G006082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ebe75c8a2b6234e5 : q11EdgeS001G006082F02AtanH2 = N3.frac (1224182812406118989743996535058458412570345745704970163823698576612769973213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanH2_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 2 4 = q11EdgeS001G006082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH2 = N3.frac (1224182812406118989743996535058458412570345745704970163823698576612769973213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebe75c8a2b6234e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F02AtanH3 = N3.frac (144657497508558642437593889517387036388514495365039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bfd8ceef7b079675
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-334864752222083364649 : Int) * (144657497508558642437593889517387036388514495365039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-48440697060270131445726591276823779620118965966754830914904176603106311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH3) = N3.frac (-48440697060270131445726591276823779620118965966754830914904176603106311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-48440697060270131445726591276823779620118965966754830914904176603106311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224182812406118989743996535058458412570345745704970163823698576612769973213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH3)) = N3.frac (1224182812406118989743996535058458412570345745704970163823698576612769973213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224182812406118989743996535058458412570345745704970163823698576612769973213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224182812406118989743996535058458412570345745704970163823698576612769973213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH3)) = q11EdgeS001G006082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F02AtanDown ^ 2) 2 3 q11EdgeS001G006082F02AtanH3 q11EdgeS001G006082F02AtanH2 q11EdgeS001G006082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56530086c1c07bf9 : q11EdgeS001G006082F02AtanH1 = N3.frac (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanH1_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 1 5 = q11EdgeS001G006082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH1 = N3.frac (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56530086c1c07bf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F02AtanH2 = N3.frac (1224182812406118989743996535058458412570345745704970163823698576612769973213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebe75c8a2b6234e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-334864752222083364649 : Int) * (1224182812406118989743996535058458412570345745704970163823698576612769973213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-409935674150908196707740427879409455481662642860411678683624910044311936250773945407020641147237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH2) = N3.frac (-409935674150908196707740427879409455481662642860411678683624910044311936250773945407020641147237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-409935674150908196707740427879409455481662642860411678683624910044311936250773945407020641147237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH2)) = N3.frac (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH2)) = q11EdgeS001G006082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F02AtanDown ^ 2) 1 4 q11EdgeS001G006082F02AtanH2 q11EdgeS001G006082F02AtanH1 q11EdgeS001G006082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5e85584eda5347a : q11EdgeS001G006082F02AtanH0 = N3.frac (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanH0_exact : hsum (-q11EdgeS001G006082F02AtanDown ^ 2) 0 6 = q11EdgeS001G006082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge8 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (-334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F02AtanH0 = N3.frac (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5e85584eda5347a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F02AtanH1 = N3.frac (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56530086c1c07bf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-334864752222083364649 : Int) * (2466655090814500236969542330197953282910642060679073537610149432124619471340389061331114189770598043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-825995845802938161853415890498843517013451215092177692606092835287912764702682631470209571750340908497162246842374781907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH1) = N3.frac (-825995845802938161853415890498843517013451215092177692606092835287912764702682631470209571750340908497162246842374781907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-825995845802938161853415890498843517013451215092177692606092835287912764702682631470209571750340908497162246842374781907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH1)) = N3.frac (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F02AtanDown ^ 2)) * q11EdgeS001G006082F02AtanH1)) = q11EdgeS001G006082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F02AtanDown ^ 2) 0 5 q11EdgeS001G006082F02AtanH1 q11EdgeS001G006082F02AtanH0 q11EdgeS001G006082F02AtanH1_exact hBridge33
theorem q11EdgeS001G006082F02AtanP0_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f144d4267ef5db2f : q11EdgeS001G006082F02AtanP1 = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanP1_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP1 = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f144d4267ef5db2f
  have hBridge2 : q11EdgeS001G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge10 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (334864752222083364649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02AtanP0 * (q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334864752222083364649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (334864752222083364649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F02AtanP0 * (q11EdgeS001G006082F02AtanDown ^ 2)) = q11EdgeS001G006082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02AtanDown ^ 2) 0 q11EdgeS001G006082F02AtanP0 q11EdgeS001G006082F02AtanP1 q11EdgeS001G006082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ab2b51d91f23ed7 : q11EdgeS001G006082F02AtanP2 = N3.frac (112134402280757285702346924949820702893201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanP2_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP2 = N3.frac (112134402280757285702346924949820702893201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ab2b51d91f23ed7
  have hBridge2 : q11EdgeS001G006082F02AtanP1 = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f144d4267ef5db2f
  have hBridge3 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge10 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334864752222083364649 : Int) * (334864752222083364649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (112134402280757285702346924949820702893201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02AtanP1 * (q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (112134402280757285702346924949820702893201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112134402280757285702346924949820702893201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (112134402280757285702346924949820702893201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F02AtanP1 * (q11EdgeS001G006082F02AtanDown ^ 2)) = q11EdgeS001G006082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02AtanDown ^ 2) 1 q11EdgeS001G006082F02AtanP1 q11EdgeS001G006082F02AtanP2 q11EdgeS001G006082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16bd6224f1ff9d97 : q11EdgeS001G006082F02AtanP3 = N3.frac (37549858835317208200324626397782108327532302538952246985851449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanP3_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP3 = N3.frac (37549858835317208200324626397782108327532302538952246985851449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16bd6224f1ff9d97
  have hBridge2 : q11EdgeS001G006082F02AtanP2 = N3.frac (112134402280757285702346924949820702893201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ab2b51d91f23ed7
  have hBridge3 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge10 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112134402280757285702346924949820702893201 : Int) * (334864752222083364649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (37549858835317208200324626397782108327532302538952246985851449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02AtanP2 * (q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (37549858835317208200324626397782108327532302538952246985851449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37549858835317208200324626397782108327532302538952246985851449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (37549858835317208200324626397782108327532302538952246985851449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F02AtanP2 * (q11EdgeS001G006082F02AtanDown ^ 2)) = q11EdgeS001G006082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02AtanDown ^ 2) 2 q11EdgeS001G006082F02AtanP2 q11EdgeS001G006082F02AtanP3 q11EdgeS001G006082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9682fcaaebe1f789 : q11EdgeS001G006082F02AtanP4 = N3.frac (12574124174862704757576298326523306099609574550246590397844613371982406492012026401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanP4_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP4 = N3.frac (12574124174862704757576298326523306099609574550246590397844613371982406492012026401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9682fcaaebe1f789
  have hBridge2 : q11EdgeS001G006082F02AtanP3 = N3.frac (37549858835317208200324626397782108327532302538952246985851449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16bd6224f1ff9d97
  have hBridge3 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge10 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37549858835317208200324626397782108327532302538952246985851449 : Int) * (334864752222083364649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12574124174862704757576298326523306099609574550246590397844613371982406492012026401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02AtanP3 * (q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (12574124174862704757576298326523306099609574550246590397844613371982406492012026401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12574124174862704757576298326523306099609574550246590397844613371982406492012026401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12574124174862704757576298326523306099609574550246590397844613371982406492012026401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F02AtanP3 * (q11EdgeS001G006082F02AtanDown ^ 2)) = q11EdgeS001G006082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02AtanDown ^ 2) 3 q11EdgeS001G006082F02AtanP3 q11EdgeS001G006082F02AtanP4 q11EdgeS001G006082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_850331da7561b7ef : q11EdgeS001G006082F02AtanP5 = N3.frac (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanP5_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP5 = N3.frac (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_850331da7561b7ef
  have hBridge2 : q11EdgeS001G006082F02AtanP4 = N3.frac (12574124174862704757576298326523306099609574550246590397844613371982406492012026401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9682fcaaebe1f789
  have hBridge3 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge10 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12574124174862704757576298326523306099609574550246590397844613371982406492012026401 : Int) * (334864752222083364649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02AtanP4 * (q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F02AtanP4 * (q11EdgeS001G006082F02AtanDown ^ 2)) = q11EdgeS001G006082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02AtanDown ^ 2) 4 q11EdgeS001G006082F02AtanP4 q11EdgeS001G006082F02AtanP5 q11EdgeS001G006082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39e2f0814c795fd2 : q11EdgeS001G006082F02AtanP6 = N3.frac (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanP6_exact : (q11EdgeS001G006082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G006082F02AtanP6 = N3.frac (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39e2f0814c795fd2
  have hBridge2 : q11EdgeS001G006082F02AtanP5 = N3.frac (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_850331da7561b7ef
  have hBridge3 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18299310157 : Int) * (18299310157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (334864752222083364649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F02AtanDown ^ 2) = (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanDown) := pow_two q11EdgeS001G006082F02AtanDown
  have hBridge10 : (q11EdgeS001G006082F02AtanDown ^ 2) = N3.frac (334864752222083364649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4210630976225108066962847560376486125954731335510475093793981499538239553441187462766369316906698098249 : Int) * (334864752222083364649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F02AtanP5 * (q11EdgeS001G006082F02AtanDown ^ 2)) = N3.frac (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F02AtanP5 * (q11EdgeS001G006082F02AtanDown ^ 2)) = q11EdgeS001G006082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F02AtanDown ^ 2) 5 q11EdgeS001G006082F02AtanP5 q11EdgeS001G006082F02AtanP6 q11EdgeS001G006082F02AtanP5_exact hBridge19
def q11EdgeS001G006082F02AtanSeries : QI := ⟨((2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Rat) / (45045 * 2 ^ 520)), ((2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082F02AtanShifted : QI := ⟨((2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Rat) / (45045 * 2 ^ 520)), ((2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082F02AtanPositive : QI := ⟨((4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G006082F02AtanValue : QI := ⟨((1708811205337 : Rat) / 1099511627776), ((1708811205339 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_78ee35d12b9da8a9 : q11EdgeS001G006082F02AtanSeries.lo = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00b1293c7a6b08d7 : q11EdgeS001G006082F02AtanSeries.hi = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanSeries_exact : atser q11EdgeS001G006082F02AtanRatio = q11EdgeS001G006082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082F02AtanRatio q11EdgeS001G006082F02AtanDown q11EdgeS001G006082F02AtanUp q11EdgeS001G006082F02AtanH0 q11EdgeS001G006082F02AtanP6 q11EdgeS001G006082F02AtanSeries
    q11EdgeS001G006082F02AtanDown_exact q11EdgeS001G006082F02AtanUp_exact q11EdgeS001G006082F02AtanH0_exact q11EdgeS001G006082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02AtanDown = N3.frac (18299310157) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082F02AtanUp = N3.frac (9149655079) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082F02AtanH0 = N3.frac (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5e85584eda5347a
  have hBridge7 : q11EdgeS001G006082F02AtanP6 = N3.frac (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39e2f0814c795fd2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18299310157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18299310157 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18299310157 : Int) * (8946669831725335324995906515099937301035417120938167294265628577578056097523652056760250939543927245016907328638727689765933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (163717886123016909546928488075190756522900575137915502136920224885663584405730348630006800531864980782406919915686406596890882699481481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanH0) = N3.frac (163717886123016909546928488075190756522900575137915502136920224885663584405730348630006800531864980782406919915686406596890882699481481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18299310157 : Int) * (1409991898552249803512088865864018637885763083928037978136497956749741972823184666171163653315481573109418293711987495399601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) = N3.frac (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) / (13 : Rat)) = N3.frac (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((163717886123016909546928488075190756522900575137915502136920224885663584405730348630006800531864980782406919915686406596890882699481481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanH0) - ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) / (13 : Rat))) = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((163717886123016909546928488075190756522900575137915502136920224885663584405730348630006800531864980782406919915686406596890882699481481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25801879070464898424610022055392046841100249407419988830394960992360299990412521126752629341625218676147516254485382007222909353047357 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2572996135668955637644976778358187986438000999828892109672998451676982796742897379381175020995099276045527312187760538585359095522882790527837949775612777338533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanH0) + ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) / (13 : Rat))) = N3.frac (2572996135668955637644976778358187986438000999828892109672998451676982796742897379381175020995099276045527312187760538585359095522882790527837949775612777338533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9149655079 : Int) * 1099511627776 - (18299310157 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G006082F02AtanUp - q11EdgeS001G006082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2572996135668955637644976778358187986438000999828892109672998451676982796742897379381175020995099276045527312187760538585359095522882790527837949775612777338533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanH0) + ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F02AtanUp - q11EdgeS001G006082F02AtanDown)) = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082F02AtanSeries.lo = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78ee35d12b9da8a9
  have hBridge52 : q11EdgeS001G006082F02AtanSeries.hi = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00b1293c7a6b08d7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanH0) - ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) / (13 : Rat))) = q11EdgeS001G006082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanH0) + ((q11EdgeS001G006082F02AtanDown * q11EdgeS001G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F02AtanUp - q11EdgeS001G006082F02AtanDown)) = q11EdgeS001G006082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7b8f40b46695b61 : q11EdgeS001G006082F02AtanShifted.lo = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6087bf82a3859d65 : q11EdgeS001G006082F02AtanShifted.hi = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanShifted_exact : atanS q11EdgeS001G006082F02AtanReduced = q11EdgeS001G006082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082F02AtanReduced q11EdgeS001G006082F02AtanRatio q11EdgeS001G006082F02AtanIndex q11EdgeS001G006082F02AtanSeries q11EdgeS001G006082F02AtanShifted
    q11EdgeS001G006082F02AtanIndex_exact q11EdgeS001G006082F02AtanRatio_exact q11EdgeS001G006082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02AtanSeries.lo = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78ee35d12b9da8a9
  have hBridge5 : q11EdgeS001G006082F02AtanSeries.hi = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00b1293c7a6b08d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082F02AtanSeries.lo) = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082F02AtanSeries.hi) = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082F02AtanShifted.lo = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7b8f40b46695b61
  have hBridge17 : q11EdgeS001G006082F02AtanShifted.hi = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6087bf82a3859d65
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082F02AtanSeries.lo) = q11EdgeS001G006082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082F02AtanSeries.hi) = q11EdgeS001G006082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26bbb94b2d37ff01 : q11EdgeS001G006082F02AtanPositive.lo = N3.frac (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29853ab6f1eadcaa : q11EdgeS001G006082F02AtanPositive.hi = N3.frac (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F02AtanPositive_exact : atanP q11EdgeS001G006082F02AtanMagnitude = q11EdgeS001G006082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082F02AtanMagnitude q11EdgeS001G006082F02AtanReduced q11EdgeS001G006082F02AtanShifted q11EdgeS001G006082F02AtanPositive
    q11EdgeS001G006082F02AtanReduced_exact q11EdgeS001G006082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02AtanMagnitude = N3.frac (24546957363566774582261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (24546957363566774582261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24138419268216774582260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082F02AtanShifted.lo = N3.frac (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7b8f40b46695b61
  have hBridge24 : q11EdgeS001G006082F02AtanShifted.hi = N3.frac (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6087bf82a3859d65
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2572996135809574801093960648420772033654034176071337713009342077167433521989222249356311363353418464458022308028654942697722856851208244592311490587234618316453 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F02AtanShifted.hi) = N3.frac (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2572996135668955637644797971336229664691918452376048242788389626948589376220302742301497964116165717274118916466423075819933393235239206830527895013796159154523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F02AtanShifted.lo) = N3.frac (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082F02AtanPositive.lo = N3.frac (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26bbb94b2d37ff01
  have hBridge46 : q11EdgeS001G006082F02AtanPositive.hi = N3.frac (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29853ab6f1eadcaa
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F02AtanShifted.hi) = q11EdgeS001G006082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F02AtanShifted.lo) = q11EdgeS001G006082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082F02AtanValue_exact : atanI q11EdgeS001G006082F02AtanArgument = q11EdgeS001G006082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082F02AtanArgument q11EdgeS001G006082F02AtanMagnitude q11EdgeS001G006082F02AtanPositive q11EdgeS001G006082F02AtanValue
    q11EdgeS001G006082F02AtanMagnitude_exact q11EdgeS001G006082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02AtanArgument = N3.frac (24546957363566774582261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (24546957363566774582261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24546957363566774582261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F02AtanPositive.lo = N3.frac (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26bbb94b2d37ff01
  have hBridge10 : q11EdgeS001G006082F02AtanPositive.hi = N3.frac (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29853ab6f1eadcaa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708811205337 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1544015112026917915752920272219642666364933879877939830141982856593183505498831077118573247879614710360929277375411791425179483990164623292268601178753480640112748749737951232 rfl
  have hInt13 : (4583198589073417005297458550851919336129728989542837152683793074275269098828784083395021525169375464063013345469409811411767620877224582140802020215516029708586414946185061807 : Int) * 1099511627776 < ((1708811205337 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1404982486626716294941962325652341409867038939402257238703514336924623431682140229375764778296792344816304536355107076547024342432023527309475069326515357759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G006082F02AtanPositive.lo) = N3.frac (1708811205337) 1099511627776 := root129_rdn_cert (1708811205337 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708811205339 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1544015128242953520805922140980104298220402317748692025622766821993070170372037974704039643807076325842853397335247209023498550035969690488380304116393961145878453218101428223 rfl
  have hInt17 : (4583198589076099103003723517885038550292374616134173266878676549253834927651575250145974157710605118172082314034324894685658502310378539047835730608411853181816271299199687249 : Int) * 1099511627776 ≤ (1708811205339 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1404982470410680689888960456891879778011570501531505043222730371524736766808933331790298382369330729334380416395271658948705276386218460113363366388874877254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G006082F02AtanPositive.hi) = N3.frac (1708811205339) 1099511627776 := root129_rup_cert (1708811205339 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082F02AtanValue.lo = N3.frac (1708811205337) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082F02AtanValue.hi = N3.frac (1708811205339) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708811205337 : Int) * 1099511627776 = (1708811205337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082F02AtanPositive.lo) = q11EdgeS001G006082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708811205339 : Int) * 1099511627776 = (1708811205339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082F02AtanPositive.hi) = q11EdgeS001G006082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082F02 : EV := ⟨⟨((3320263922791 : Rat) / 1099511627776), ((1660131961451 : Rat) / 549755813888)⟩, ⟨((3496482621741 : Rat) / 2199023255552), ((1748241310893 : Rat) / 1099511627776)⟩, ⟨((1708811205337 : Rat) / 1099511627776), ((1708811205339 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082F02AtU_exact : edge q11EdgeS001G006082F02U q11EdgeS001G006082Y = q11EdgeS001G006082F02 := by
  refine q11Edge082_exact q11EdgeS001G006082F02U q11EdgeS001G006082Y q11EdgeS001G006082F02LogArgument q11EdgeS001G006082F02AtanArgument q11EdgeS001G006082F02LogValue q11EdgeS001G006082F02AtanValue q11EdgeS001G006082F02
    q11EdgeS001G006082F02LogArgument_exact q11EdgeS001G006082F02AtanArgument_exact q11EdgeS001G006082F02LogValue_exact q11EdgeS001G006082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F02U = N3.frac (24546957363566774582261) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (24546957363566774582261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24546957363566774582261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082F02LogValue.lo = N3.frac (3496482621741) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082F02LogValue.hi = N3.frac (1748241310893) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496482621741 : Int) * (2199023255552 : Int) = (3496482621741 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) = N3.frac (3496482621741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748241310893 : Int) * (1099511627776 : Int) = (1748241310893 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) = N3.frac (1748241310893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082F02AtanValue.lo = N3.frac (1708811205337) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082F02AtanValue.hi = N3.frac (1708811205339) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496482621741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297459366189 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297459366189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24546957363566774582261 : Int) * (1297459366189 : Int) * (11009113890461116484987534704640000 : Int) = (31848679742801753789879392302573329 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) - (1 : Rat))) = N3.frac (31848679742801753789879392302573329) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1708811205337 : Int) * (8600870226922747253896511488 : Int) = (1090803867407993335754609375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.lo) = N3.frac (1090803867407993335754609375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31848679742801753789879392302573329 : Int) * 8600870226922747253896511488 + (1090803867407993335754609375 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (33244908693083985259645292302573329 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.lo)) = N3.frac (33244908693083985259645292302573329) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748241310893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648729683117 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) - (1 : Rat)) = N3.frac (648729683117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24546957363566774582261 : Int) * (648729683117 : Int) * (5504556945230558242493767352320000 : Int) = (15924339871953183435619948579387537 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) - (1 : Rat))) = N3.frac (15924339871953183435619948579387537) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1708811205339 : Int) * (8600870226922747253896511488 : Int) = (1090803867409270017302578125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.hi) = N3.frac (1090803867409270017302578125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15924339871953183435619948579387537 : Int) * 8600870226922747253896511488 + (1090803867409270017302578125 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (16622454347095116246693598579387537 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.hi)) = N3.frac (16622454347095116246693598579387537) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3320263922791 : Int) * 11009113890461116484987534704640000 ≤ (33244908693083985259645292302573329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1951330011476104813466132942946304 rfl
  have hInt80 : (33244908693083985259645292302573329 : Int) * 1099511627776 < ((3320263922791 : Int)+1) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9057783878985011671521401761693695 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.lo))) = N3.frac (3320263922791) 1099511627776 := root129_rdn_cert (3320263922791 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3320263922902 : Int)-1) * 5504556945230558242493767352320000 < (16622454347095116246693598579387537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3640249377506125685068584517107711 rfl
  have hInt84 : (16622454347095116246693598579387537 : Int) * 1099511627776 ≤ (3320263922902 : Int) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1864307567724432557425182835212288 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.hi))) = N3.frac (3320263922902) 1099511627776 := root129_rup_cert (3320263922902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082F02.g.lo = N3.frac (3320263922791) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3320263922791 : Int) * 1099511627776 = (3320263922791 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.lo))) = q11EdgeS001G006082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082F02.g.hi = N3.frac (1660131961451) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3320263922902 : Int) * 549755813888 = (1660131961451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F02AtanValue.hi))) = q11EdgeS001G006082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082F02.l.lo = N3.frac (3496482621741) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496482621741 : Int) * 2199023255552 = (3496482621741 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.lo) = q11EdgeS001G006082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082F02.l.hi = N3.frac (1748241310893) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748241310893 : Int) * 1099511627776 = (1748241310893 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F02LogValue.hi) = q11EdgeS001G006082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082F02.a.lo = N3.frac (1708811205337) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708811205337 : Int) * 1099511627776 = (1708811205337 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082F02AtanValue.lo = q11EdgeS001G006082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082F02.a.hi = N3.frac (1708811205339) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708811205339 : Int) * 1099511627776 = (1708811205339 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082F02AtanValue.hi = q11EdgeS001G006082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082F02_exact : edge (q11EdgeS001G006082X + frequencyEdge 2) q11EdgeS001G006082Y = q11EdgeS001G006082F02 := by
  rw [q11EdgeS001G006082F02U_exact]
  exact q11EdgeS001G006082F02AtU_exact

end Li2Lean.P0.Q11Data
end
