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
def q11EdgeS001G006082P03U : Rat := ((2225516389880312829159 : Rat) / 1251591344323641861250)
def q11EdgeS001G006082P03LogArgument : Rat := ((4963354662585413434981980100883922720647281 : Rat) / 1566480893185861040297842094353364251562500)
def q11EdgeS001G006082P03AtanArgument : Rat := ((2225516389880312829159 : Rat) / 102134523837500000000)
theorem q11EdgeS001G006082P03U_exact : q11EdgeS001G006082X - pinnedEdge 3 = q11EdgeS001G006082P03U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (20 : Int) * 5006365377294567445000) * (1251591344323641861250 : Int) = (2225516389880312829159 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 3) = N3.frac (2225516389880312829159) (1251591344323641861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P03U = N3.frac (2225516389880312829159) (1251591344323641861250) := rfl
  have hInt9 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225516389880312829159 : Int) * 1251591344323641861250 = (2225516389880312829159 : Int) * 1251591344323641861250 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 3) = q11EdgeS001G006082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P03LogArgument_exact : q11EdgeS001G006082P03U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P03LogArgument := by
  have hBridge1 : q11EdgeS001G006082P03U = N3.frac (2225516389880312829159) (1251591344323641861250) := rfl
  have hInt2 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225516389880312829159 : Int) * (2225516389880312829159 : Int) * (1566480893185861040297842094353364251562500 : Int) = (4952923201625900579255573850883922720647281 : Int) * 1251591344323641861250 * 1251591344323641861250 := rfl
  have hBridge6 : (q11EdgeS001G006082P03U * q11EdgeS001G006082P03U) = N3.frac (4952923201625900579255573850883922720647281) (1566480893185861040297842094353364251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03U ^ 2) = (q11EdgeS001G006082P03U * q11EdgeS001G006082P03U) := pow_two q11EdgeS001G006082P03U
  have hBridge8 : (q11EdgeS001G006082P03U ^ 2) = N3.frac (4952923201625900579255573850883922720647281) (1566480893185861040297842094353364251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4952923201625900579255573850883922720647281 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 1566480893185861040297842094353364251562500) * (1566480893185861040297842094353364251562500 : Int) = (4963354662585413434981980100883922720647281 : Int) * 1566480893185861040297842094353364251562500 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P03U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (4963354662585413434981980100883922720647281) (1566480893185861040297842094353364251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P03LogArgument = N3.frac (4963354662585413434981980100883922720647281) (1566480893185861040297842094353364251562500) := rfl
  have hInt23 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4963354662585413434981980100883922720647281 : Int) * 1566480893185861040297842094353364251562500 = (4963354662585413434981980100883922720647281 : Int) * 1566480893185861040297842094353364251562500 := rfl
  have hBridge26 : ((q11EdgeS001G006082P03U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P03AtanArgument_exact : q11EdgeS001G006082P03U / q11EdgeS001G006082Y = q11EdgeS001G006082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P03U = N3.frac (2225516389880312829159) (1251591344323641861250) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (102134523837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225516389880312829159 : Int) * 1001273075458913489 * (102134523837500000000 : Int) = (2225516389880312829159 : Int) * 1251591344323641861250 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P03U / q11EdgeS001G006082Y) = N3.frac (2225516389880312829159) (102134523837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P03AtanArgument = N3.frac (2225516389880312829159) (102134523837500000000) := rfl
  have hInt10 : (102134523837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (102134523837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2225516389880312829159 : Int) * 102134523837500000000 = (2225516389880312829159 : Int) * 102134523837500000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P03U / q11EdgeS001G006082Y) = q11EdgeS001G006082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P03LogK : Int := 2
def q11EdgeS001G006082P03LogDown : Rat := ((870943620829 : Rat) / 1099511627776)
def q11EdgeS001G006082P03LogUp : Rat := ((435471810415 : Rat) / 549755813888)
def q11EdgeS001G006082P03LogY : Rat := ((-228568006947 : Rat) / 1970455248605)
theorem q11EdgeS001G006082P03LogK_exact : logRed q11EdgeS001G006082P03LogArgument = q11EdgeS001G006082P03LogK := by
  have hBridge1 : q11EdgeS001G006082P03LogArgument = N3.frac (4963354662585413434981980100883922720647281) (1566480893185861040297842094353364251562500) := rfl
  have hInt2 : (1566480893185861040297842094353364251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-217336785995789720778235795511674854590879 : Int) * 4963354662585413434981980100883922720647281 + (688626050158622868932368162894463478501324 : Int) * 1566480893185861040297842094353364251562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P03LogArgument.num = (4963354662585413434981980100883922720647281 : Int) ∧ q11EdgeS001G006082P03LogArgument.den = (1566480893185861040297842094353364251562500 : Nat) := N3.canonical hInt2 (-217336785995789720778235795511674854590879) (688626050158622868932368162894463478501324) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4963354662585413434981980100883922720647281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4963354662585413434981980100883922720647281 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4963354662585413434981980100883922720647281 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566480893185861040297842094353364251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566480893185861040297842094353364251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566480893185861040297842094353364251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3132961786371722080595684188706728503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4963354662585413434981980100883922720647281 : Int) * 1 * (3132961786371722080595684188706728503125000 : Int) = (4963354662585413434981980100883922720647281 : Int) * 1566480893185861040297842094353364251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P03LogArgument / pow2z (1 : Int)) = N3.frac (4963354662585413434981980100883922720647281) (3132961786371722080595684188706728503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3132961786371722080595684188706728503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132961786371722080595684188706728503124999 rfl
  have hInt41 : (4 : Int) * 3132961786371722080595684188706728503125000 < (4963354662585413434981980100883922720647281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358216842269351982563203547824854149441842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4963354662585413434981980100883922720647281 : Int) - (Nat.log2 1566480893185861040297842094353364251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G006082P03LogDown_exact : rdn (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK) = q11EdgeS001G006082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogArgument = N3.frac (4963354662585413434981980100883922720647281) (1566480893185861040297842094353364251562500) := rfl
  have hInt10 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4963354662585413434981980100883922720647281 : Int) * 1 * (6265923572743444161191368377413457006250000 : Int) = (4963354662585413434981980100883922720647281 : Int) * 1566480893185861040297842094353364251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK) = N3.frac (4963354662585413434981980100883922720647281) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6265923572743444161191368377413457006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870943620829 : Int) * 6265923572743444161191368377413457006250000 ≤ (4963354662585413434981980100883922720647281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5927939710787384944875700393588973477227056 rfl
  have hInt18 : (4963354662585413434981980100883922720647281 : Int) * 1099511627776 < ((870943620829 : Int)+1) * 6265923572743444161191368377413457006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337983861956059216315667983824483529022943 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK)) = N3.frac (870943620829) 1099511627776 := root129_rdn_cert (870943620829 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P03LogDown = N3.frac (870943620829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870943620829 : Int) * 1099511627776 = (870943620829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK)) = q11EdgeS001G006082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P03LogUp_exact : rup (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK) = q11EdgeS001G006082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogArgument = N3.frac (4963354662585413434981980100883922720647281) (1566480893185861040297842094353364251562500) := rfl
  have hInt10 : (1566480893185861040297842094353364251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4963354662585413434981980100883922720647281 : Int) * 1 * (6265923572743444161191368377413457006250000 : Int) = (4963354662585413434981980100883922720647281 : Int) * 1566480893185861040297842094353364251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK) = N3.frac (4963354662585413434981980100883922720647281) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6265923572743444161191368377413457006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870943620830 : Int)-1) * 6265923572743444161191368377413457006250000 < (4963354662585413434981980100883922720647281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5927939710787384944875700393588973477227055 rfl
  have hInt18 : (4963354662585413434981980100883922720647281 : Int) * 1099511627776 ≤ (870943620830 : Int) * 6265923572743444161191368377413457006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337983861956059216315667983824483529022944 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK)) = N3.frac (870943620830) 1099511627776 := root129_rup_cert (870943620830 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P03LogUp = N3.frac (435471810415) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870943620830 : Int) * 549755813888 = (435471810415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P03LogArgument / pow2z q11EdgeS001G006082P03LogK)) = q11EdgeS001G006082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P03LogY_exact : logCoordinate q11EdgeS001G006082P03LogDown = q11EdgeS001G006082P03LogY := by
  have hBridge1 : q11EdgeS001G006082P03LogDown = N3.frac (870943620829) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870943620829 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228568006947 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P03LogDown - (1 : Rat)) = N3.frac (-228568006947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870943620829 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970455248605 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P03LogDown + (1 : Rat)) = N3.frac (1970455248605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228568006947 : Int) * 1099511627776 * (1970455248605 : Int) = (-228568006947 : Int) * 1099511627776 * (1970455248605 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P03LogDown - (1 : Rat)) / (q11EdgeS001G006082P03LogDown + (1 : Rat))) = N3.frac (-228568006947) (1970455248605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P03LogDown = ((q11EdgeS001G006082P03LogDown - (1 : Rat)) / (q11EdgeS001G006082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P03LogDown = N3.frac (-228568006947) (1970455248605) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt23 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228568006947 : Int) * 1970455248605 = (-228568006947 : Int) * 1970455248605 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P03LogDown = q11EdgeS001G006082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P03LogH0 : Rat := ((9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524 : Rat) / 9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875)
def q11EdgeS001G006082P03LogH1 : Rat := ((2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283 : Rat) / 7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625)
def q11EdgeS001G006082P03LogH2 : Rat := ((130022933980497858948470734530168785003539553351448809852987183755919459104 : Rat) / 643861031413859112208454364381567566637837942698847128247557483912148921875)
def q11EdgeS001G006082P03LogH3 : Rat := ((167582986140301314790986523065527165126876446952167 : Rat) / 1160799010004833383317877268469425422910017149148125)
def q11EdgeS001G006082P03LogH4 : Rat := ((43179822758502430461253556 : Rat) / 384386694788744243090156475)
def q11EdgeS001G006082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P03LogP1 : Rat := ((52243333799723840260809 : Rat) / 3882693886754992354446025)
def q11EdgeS001G006082P03LogP2 : Rat := ((2729365926509367429126723554289950041141334481 : Rat) / 15075311818244589393738665824278252245584638300625)
def q11EdgeS001G006082P03LogP3 : Rat := ((142591175160221410444293632164846255831029401135778747149757344655129 : Rat) / 58532821037623555655314033125597051512530722063531557113414316719286265625)
def q11EdgeS001G006082P03LogP4 : Rat := ((7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361 : Rat) / 227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625)
def q11EdgeS001G006082P03LogP5 : Rat := ((389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049 : Rat) / 882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625)
def q11EdgeS001G006082P03LogP6 : Rat := ((20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641 : Rat) / 3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625)
theorem q11EdgeS001G006082P03LogH6_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 6 0 = q11EdgeS001G006082P03LogH6 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P03LogH5_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 5 1 = q11EdgeS001G006082P03LogH5 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52243333799723840260809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3882693886754992354446025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH6)) = q11EdgeS001G006082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 5 0 q11EdgeS001G006082P03LogH6 q11EdgeS001G006082P03LogH5 q11EdgeS001G006082P03LogH6_exact hBridge32
theorem q11EdgeS001G006082P03LogH4_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 4 2 = q11EdgeS001G006082P03LogH4 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH4 = N3.frac (43179822758502430461253556) (384386694788744243090156475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42709632754304915898906275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52243333799723840260809 : Int) * (1 : Int) * (42709632754304915898906275 : Int) = (52243333799723840260809 : Int) * 3882693886754992354446025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH5) = N3.frac (52243333799723840260809) (42709632754304915898906275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42709632754304915898906275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384386694788744243090156475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42709632754304915898906275 + (52243333799723840260809 : Int) * 9) * (384386694788744243090156475 : Int) = (43179822758502430461253556 : Int) * 9 * 42709632754304915898906275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH5)) = N3.frac (43179822758502430461253556) (384386694788744243090156475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384386694788744243090156475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384386694788744243090156475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43179822758502430461253556 : Int) * 384386694788744243090156475 = (43179822758502430461253556 : Int) * 384386694788744243090156475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH5)) = q11EdgeS001G006082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 4 1 q11EdgeS001G006082P03LogH5 q11EdgeS001G006082P03LogH4 q11EdgeS001G006082P03LogH5_exact hBridge32
theorem q11EdgeS001G006082P03LogH3_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 3 3 = q11EdgeS001G006082P03LogH3 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH3 = N3.frac (167582986140301314790986523065527165126876446952167) (1160799010004833383317877268469425422910017149148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P03LogH4 = N3.frac (43179822758502430461253556) (384386694788744243090156475) := rfl
  have hInt19 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384386694788744243090156475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165828430000690483331125324067060774701431021306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52243333799723840260809 : Int) * (43179822758502430461253556 : Int) * (165828430000690483331125324067060774701431021306875 : Int) = (250650877087261637123028428352341489349346520756 : Int) * 3882693886754992354446025 * 384386694788744243090156475 := rfl
  have hBridge23 : ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH4) = N3.frac (250650877087261637123028428352341489349346520756) (165828430000690483331125324067060774701431021306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165828430000690483331125324067060774701431021306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1160799010004833383317877268469425422910017149148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165828430000690483331125324067060774701431021306875 + (250650877087261637123028428352341489349346520756 : Int) * 7) * (1160799010004833383317877268469425422910017149148125 : Int) = (167582986140301314790986523065527165126876446952167 : Int) * 7 * 165828430000690483331125324067060774701431021306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH4)) = N3.frac (167582986140301314790986523065527165126876446952167) (1160799010004833383317877268469425422910017149148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1160799010004833383317877268469425422910017149148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1160799010004833383317877268469425422910017149148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167582986140301314790986523065527165126876446952167 : Int) * 1160799010004833383317877268469425422910017149148125 = (167582986140301314790986523065527165126876446952167 : Int) * 1160799010004833383317877268469425422910017149148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH4)) = q11EdgeS001G006082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 3 2 q11EdgeS001G006082P03LogH4 q11EdgeS001G006082P03LogH3 q11EdgeS001G006082P03LogH4_exact hBridge32
theorem q11EdgeS001G006082P03LogH2_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 2 4 = q11EdgeS001G006082P03LogH2 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH2 = N3.frac (130022933980497858948470734530168785003539553351448809852987183755919459104) (643861031413859112208454364381567566637837942698847128247557483912148921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P03LogH3 = N3.frac (167582986140301314790986523065527165126876446952167) (1160799010004833383317877268469425422910017149148125) := rfl
  have hInt19 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1160799010004833383317877268469425422910017149148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52243333799723840260809 : Int) * (167582986140301314790986523065527165126876446952167 : Int) * (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) = (1250727697726036506779861653855271675971964811679384203475686973489674729 : Int) * 3882693886754992354446025 * 1160799010004833383317877268469425422910017149148125 := rfl
  have hBridge23 : ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH3) = N3.frac (1250727697726036506779861653855271675971964811679384203475686973489674729) (643861031413859112208454364381567566637837942698847128247557483912148921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 643861031413859112208454364381567566637837942698847128247557483912148921875 + (1250727697726036506779861653855271675971964811679384203475686973489674729 : Int) * 5) * (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) = (130022933980497858948470734530168785003539553351448809852987183755919459104 : Int) * 5 * 643861031413859112208454364381567566637837942698847128247557483912148921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH3)) = N3.frac (130022933980497858948470734530168785003539553351448809852987183755919459104) (643861031413859112208454364381567566637837942698847128247557483912148921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130022933980497858948470734530168785003539553351448809852987183755919459104 : Int) * 643861031413859112208454364381567566637837942698847128247557483912148921875 = (130022933980497858948470734530168785003539553351448809852987183755919459104 : Int) * 643861031413859112208454364381567566637837942698847128247557483912148921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH3)) = q11EdgeS001G006082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 2 3 q11EdgeS001G006082P03LogH3 q11EdgeS001G006082P03LogH2 q11EdgeS001G006082P03LogH3_exact hBridge32
theorem q11EdgeS001G006082P03LogH1_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 1 5 = q11EdgeS001G006082P03LogH1 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH1 = N3.frac (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283) (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P03LogH2 = N3.frac (130022933980497858948470734530168785003539553351448809852987183755919459104) (643861031413859112208454364381567566637837942698847128247557483912148921875) := rfl
  have hInt19 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (643861031413859112208454364381567566637837942698847128247557483912148921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2499915290590354866680349273981306171869420265594873891833810712053260589991321426736884566629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52243333799723840260809 : Int) * (130022933980497858948470734530168785003539553351448809852987183755919459104 : Int) * (2499915290590354866680349273981306171869420265594873891833810712053260589991321426736884566629296875 : Int) = (6792831541562605235693370683383250421724203457654862051696949634791449736167420605571437569455136 : Int) * 3882693886754992354446025 * 643861031413859112208454364381567566637837942698847128247557483912148921875 := rfl
  have hBridge23 : ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH2) = N3.frac (6792831541562605235693370683383250421724203457654862051696949634791449736167420605571437569455136) (2499915290590354866680349273981306171869420265594873891833810712053260589991321426736884566629296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2499915290590354866680349273981306171869420265594873891833810712053260589991321426736884566629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2499915290590354866680349273981306171869420265594873891833810712053260589991321426736884566629296875 + (6792831541562605235693370683383250421724203457654862051696949634791449736167420605571437569455136 : Int) * 3) * (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 : Int) = (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283 : Int) * 3 * 2499915290590354866680349273981306171869420265594873891833810712053260589991321426736884566629296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH2)) = N3.frac (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283) (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283 : Int) * 7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 = (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283 : Int) * 7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH2)) = q11EdgeS001G006082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 1 4 q11EdgeS001G006082P03LogH2 q11EdgeS001G006082P03LogH1 q11EdgeS001G006082P03LogH2_exact hBridge32
theorem q11EdgeS001G006082P03LogH0_exact : hsum (q11EdgeS001G006082P03LogY ^ 2) 0 6 = q11EdgeS001G006082P03LogH0 := by
  have hBridge1 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt2 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge6 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge8 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P03LogH0 = N3.frac (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524) (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P03LogH1 = N3.frac (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283) (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625) := rfl
  have hInt19 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52243333799723840260809 : Int) * (2520293785215042682387429386031455923134592875967838477988901560957634939199823688553598879337662283 : Int) * (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) = (43889516498119658654268056659784121181281433940011640786080297352888446779297486869747764330826422694632248901701027455649 : Int) * 3882693886754992354446025 * 7499745871771064600041047821943918515608260796784621675501432136159781769973964280210653699887890625 := rfl
  have hBridge23 : ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH1) = N3.frac (43889516498119658654268056659784121181281433940011640786080297352888446779297486869747764330826422694632248901701027455649) (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 + (43889516498119658654268056659784121181281433940011640786080297352888446779297486869747764330826422694632248901701027455649 : Int) * 1) * (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) = (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524 : Int) * 1 * 9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH1)) = N3.frac (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524) (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524 : Int) * 9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 = (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524 : Int) * 9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P03LogY ^ 2) * q11EdgeS001G006082P03LogH1)) = q11EdgeS001G006082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 0 5 q11EdgeS001G006082P03LogH1 q11EdgeS001G006082P03LogH0 q11EdgeS001G006082P03LogH1_exact hBridge32
theorem q11EdgeS001G006082P03LogP0_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P03LogP0 := by
  have hBridge1 : q11EdgeS001G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P03LogP1_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P03LogP1 := by
  have hBridge1 : q11EdgeS001G006082P03LogP1 = N3.frac (52243333799723840260809) (3882693886754992354446025) := rfl
  have hBridge2 : q11EdgeS001G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt4 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge8 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge10 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52243333799723840260809 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1 * 3882693886754992354446025 := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogP0 * (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52243333799723840260809 : Int) * 3882693886754992354446025 = (52243333799723840260809 : Int) * 3882693886754992354446025 := rfl
  have hBridge19 : (q11EdgeS001G006082P03LogP0 * (q11EdgeS001G006082P03LogY ^ 2)) = q11EdgeS001G006082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 0 q11EdgeS001G006082P03LogP0 q11EdgeS001G006082P03LogP1 q11EdgeS001G006082P03LogP0_exact hBridge19
theorem q11EdgeS001G006082P03LogP2_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P03LogP2 := by
  have hBridge1 : q11EdgeS001G006082P03LogP2 = N3.frac (2729365926509367429126723554289950041141334481) (15075311818244589393738665824278252245584638300625) := rfl
  have hBridge2 : q11EdgeS001G006082P03LogP1 = N3.frac (52243333799723840260809) (3882693886754992354446025) := rfl
  have hBridge3 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt4 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge8 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge10 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge9.trans hBridge8
  have hInt11 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15075311818244589393738665824278252245584638300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52243333799723840260809 : Int) * (52243333799723840260809 : Int) * (15075311818244589393738665824278252245584638300625 : Int) = (2729365926509367429126723554289950041141334481 : Int) * 3882693886754992354446025 * 3882693886754992354446025 := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogP1 * (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (2729365926509367429126723554289950041141334481) (15075311818244589393738665824278252245584638300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15075311818244589393738665824278252245584638300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15075311818244589393738665824278252245584638300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2729365926509367429126723554289950041141334481 : Int) * 15075311818244589393738665824278252245584638300625 = (2729365926509367429126723554289950041141334481 : Int) * 15075311818244589393738665824278252245584638300625 := rfl
  have hBridge19 : (q11EdgeS001G006082P03LogP1 * (q11EdgeS001G006082P03LogY ^ 2)) = q11EdgeS001G006082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 1 q11EdgeS001G006082P03LogP1 q11EdgeS001G006082P03LogP2 q11EdgeS001G006082P03LogP1_exact hBridge19
theorem q11EdgeS001G006082P03LogP3_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P03LogP3 := by
  have hBridge1 : q11EdgeS001G006082P03LogP3 = N3.frac (142591175160221410444293632164846255831029401135778747149757344655129) (58532821037623555655314033125597051512530722063531557113414316719286265625) := rfl
  have hBridge2 : q11EdgeS001G006082P03LogP2 = N3.frac (2729365926509367429126723554289950041141334481) (15075311818244589393738665824278252245584638300625) := rfl
  have hBridge3 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt4 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge8 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge10 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge9.trans hBridge8
  have hInt11 : (15075311818244589393738665824278252245584638300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58532821037623555655314033125597051512530722063531557113414316719286265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2729365926509367429126723554289950041141334481 : Int) * (52243333799723840260809 : Int) * (58532821037623555655314033125597051512530722063531557113414316719286265625 : Int) = (142591175160221410444293632164846255831029401135778747149757344655129 : Int) * 15075311818244589393738665824278252245584638300625 * 3882693886754992354446025 := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogP2 * (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (142591175160221410444293632164846255831029401135778747149757344655129) (58532821037623555655314033125597051512530722063531557113414316719286265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58532821037623555655314033125597051512530722063531557113414316719286265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58532821037623555655314033125597051512530722063531557113414316719286265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142591175160221410444293632164846255831029401135778747149757344655129 : Int) * 58532821037623555655314033125597051512530722063531557113414316719286265625 = (142591175160221410444293632164846255831029401135778747149757344655129 : Int) * 58532821037623555655314033125597051512530722063531557113414316719286265625 := rfl
  have hBridge19 : (q11EdgeS001G006082P03LogP2 * (q11EdgeS001G006082P03LogY ^ 2)) = q11EdgeS001G006082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 2 q11EdgeS001G006082P03LogP2 q11EdgeS001G006082P03LogP3 q11EdgeS001G006082P03LogP2_exact hBridge19
theorem q11EdgeS001G006082P03LogP4_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P03LogP4 := by
  have hBridge1 : q11EdgeS001G006082P03LogP4 = N3.frac (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361) (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625) := rfl
  have hBridge2 : q11EdgeS001G006082P03LogP3 = N3.frac (142591175160221410444293632164846255831029401135778747149757344655129) (58532821037623555655314033125597051512530722063531557113414316719286265625) := rfl
  have hBridge3 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt4 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge8 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge10 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge9.trans hBridge8
  have hInt11 : (58532821037623555655314033125597051512530722063531557113414316719286265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142591175160221410444293632164846255831029401135778747149757344655129 : Int) * (52243333799723840260809 : Int) * (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 : Int) = (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361 : Int) * 58532821037623555655314033125597051512530722063531557113414316719286265625 * 3882693886754992354446025 := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogP3 * (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361) (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361 : Int) * 227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 = (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361 : Int) * 227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 := rfl
  have hBridge19 : (q11EdgeS001G006082P03LogP3 * (q11EdgeS001G006082P03LogY ^ 2)) = q11EdgeS001G006082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 3 q11EdgeS001G006082P03LogP3 q11EdgeS001G006082P03LogP4 q11EdgeS001G006082P03LogP3_exact hBridge19
theorem q11EdgeS001G006082P03LogP5_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P03LogP5 := by
  have hBridge1 : q11EdgeS001G006082P03LogP5 = N3.frac (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049) (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625) := rfl
  have hBridge2 : q11EdgeS001G006082P03LogP4 = N3.frac (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361) (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625) := rfl
  have hBridge3 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt4 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge8 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge10 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge9.trans hBridge8
  have hInt11 : (227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7449438360790337686004853588056369276167799370421678267907861967827992506141302877519539361 : Int) * (52243333799723840260809 : Int) * (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 : Int) = (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049 : Int) * 227265026417304987880031752180118742897220024144988535621255519277569144544665584248807687875390625 * 3882693886754992354446025 := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogP4 * (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049) (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049 : Int) * 882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 = (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049 : Int) * 882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 := rfl
  have hBridge19 : (q11EdgeS001G006082P03LogP4 * (q11EdgeS001G006082P03LogY ^ 2)) = q11EdgeS001G006082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 4 q11EdgeS001G006082P03LogP4 q11EdgeS001G006082P03LogP5 q11EdgeS001G006082P03LogP4_exact hBridge19
theorem q11EdgeS001G006082P03LogP6_exact : (q11EdgeS001G006082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P03LogP6 := by
  have hBridge1 : q11EdgeS001G006082P03LogP6 = N3.frac (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641) (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625) := rfl
  have hBridge2 : q11EdgeS001G006082P03LogP5 = N3.frac (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049) (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625) := rfl
  have hBridge3 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hInt4 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge8 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge10 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge9.trans hBridge8
  have hInt11 : (882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389183494903237208589835864204956674493260939828456699580428195759404725695984829753908726190512967993059781203049 : Int) * (52243333799723840260809 : Int) * (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 : Int) = (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641 : Int) * 882400528743681918417142548218879313193445758110149753182636309423745923001158118700784617793902614726131625622902353515625 * 3882693886754992354446025 := rfl
  have hBridge15 : (q11EdgeS001G006082P03LogP5 * (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641) (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641 : Int) * 3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 = (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641 : Int) * 3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 := rfl
  have hBridge19 : (q11EdgeS001G006082P03LogP5 * (q11EdgeS001G006082P03LogY ^ 2)) = q11EdgeS001G006082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03LogY ^ 2) 5 q11EdgeS001G006082P03LogP5 q11EdgeS001G006082P03LogP6 q11EdgeS001G006082P03LogP5_exact hBridge19
def q11EdgeS001G006082P03LogPositive : QI := ⟨((317003006981 : Rat) / 274877906944), ((1268012027929 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P03LogPositive_exact : logPos q11EdgeS001G006082P03LogArgument q11EdgeS001G006082P03LogK = q11EdgeS001G006082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P03LogArgument q11EdgeS001G006082P03LogK q11EdgeS001G006082P03LogDown q11EdgeS001G006082P03LogUp q11EdgeS001G006082P03LogY q11EdgeS001G006082P03LogH0 q11EdgeS001G006082P03LogP6 q11EdgeS001G006082P03LogPositive
    q11EdgeS001G006082P03LogDown_exact q11EdgeS001G006082P03LogUp_exact q11EdgeS001G006082P03LogY_exact q11EdgeS001G006082P03LogH0_exact q11EdgeS001G006082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03LogDown = N3.frac (870943620829) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P03LogUp = N3.frac (435471810415) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082P03LogY = N3.frac (-228568006947) (1970455248605) := rfl
  have hBridge7 : q11EdgeS001G006082P03LogH0 = N3.frac (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524) (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875) := rfl
  have hBridge8 : q11EdgeS001G006082P03LogP6 = N3.frac (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641) (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870943620829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870943620828 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970455248605 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970455248604 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228568006947 : Int) * 1 < (0 : Int) * 1970455248605 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228568006946 rfl
  have hBridge16 : q11EdgeS001G006082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082P03LogY) = N3.frac (228568006947) (1970455248605) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228568006947) (1970455248605))
  have hInt18 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228568006947 : Int) * (9750295332678620761242836087067456566309184773151658925795079701014093599792036792578378560063755184682080130753626916127524 : Int) * (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) = (-2228605571334988666274130987102816709305778511379634996435704334599808028862174503361334428758648251815320959312505665310882091969909228 : Int) * 1970455248605 * 9706405816180501102588568030407672445127903339211647285008999403661205153012739305708630795732928761987447881851925888671875 := rfl
  have hBridge22 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0) = N3.frac (-2228605571334988666274130987102816709305778511379634996435704334599808028862174503361334428758648251815320959312505665310882091969909228) (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2228605571334988666274130987102816709305778511379634996435704334599808028862174503361334428758648251815320959312505665310882091969909228 : Int) * (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) = (-4457211142669977332548261974205633418611557022759269992871408669199616057724349006722668857517296503630641918625011330621764183939818456 : Int) * 1 * 19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) = N3.frac (-4457211142669977332548261974205633418611557022759269992871408669199616057724349006722668857517296503630641918625011330621764183939818456) (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6750959266297720135685535526449925749215239749776481249269279613279889584054824511948622436353391422826210519817148679107251181821463725092476538439405517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228568006947 : Int) * (20332243233572943376489102475565247222937038202162264471796496031554157884163752879336009370563039409552547140526387764881094463946006641 : Int) * (6750959266297720135685535526449925749215239749776481249269279613279889584054824511948622436353391422826210519817148679107251181821463725092476538439405517578125 : Int) = (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * 1970455248605 * 3426091138622466698527599939605798033203407185266061877180634237670139601295015076214072086981940840405291108327646504646232415480106916758056640625 := rfl
  have hBridge32 : ((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) = N3.frac (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027) (6750959266297720135685535526449925749215239749776481249269279613279889584054824511948622436353391422826210519817148679107251181821463725092476538439405517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970455248605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228568006947 : Int) * (-228568006947 : Int) * (3882693886754992354446025 : Int) = (52243333799723840260809 : Int) * 1970455248605 * 1970455248605 := rfl
  have hBridge37 : (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) = N3.frac (52243333799723840260809) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082P03LogY ^ 2) = (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogY) := pow_two q11EdgeS001G006082P03LogY
  have hBridge39 : (q11EdgeS001G006082P03LogY ^ 2) = N3.frac (52243333799723840260809) (3882693886754992354446025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3882693886754992354446025 - (52243333799723840260809 : Int) * 1) * (3882693886754992354446025 : Int) = (3830450552955268514185216 : Int) * 1 * 3882693886754992354446025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2)) = N3.frac (3830450552955268514185216) (3882693886754992354446025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6750959266297720135685535526449925749215239749776481249269279613279889584054824511948622436353391422826210519817148679107251181821463725092476538439405517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3882693886754992354446025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6660122175168628422691618138499236770903144874703147414612660273330734308954486636826681274785133326556507775181889792446612568638545497445098533683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3830450552955268514185216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * 3882693886754992354446025 * (6660122175168628422691618138499236770903144874703147414612660273330734308954486636826681274785133326556507775181889792446612568638545497445098533683200000000000 : Int) = (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * 6750959266297720135685535526449925749215239749776481249269279613279889584054824511948622436353391422826210519817148679107251181821463725092476538439405517578125 * (3830450552955268514185216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))) = N3.frac (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027) (6660122175168628422691618138499236770903144874703147414612660273330734308954486636826681274785133326556507775181889792446612568638545497445098533683200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6660122175168628422691618138499236770903144874703147414612660273330734308954486636826681274785133326556507775181889792446612568638545497445098533683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * (3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 : Int) = (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * 1 * 6660122175168628422691618138499236770903144874703147414612660273330734308954486636826681274785133326556507775181889792446612568638545497445098533683200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2)))) = N3.frac (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027) (3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G006082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G006082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435471810415 : Int) * 1099511627776 - (870943620829 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G006082P03LogUp - q11EdgeS001G006082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870943620829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870943620829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870943620829 : Int) = (1 : Int) * 1099511627776 * (870943620829 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082P03LogUp - q11EdgeS001G006082P03LogDown) / q11EdgeS001G006082P03LogDown) = N3.frac (1) (870943620829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7326134392685491264960779952349160447993459362173462156073926300663807739849935300509349402263646659212158552700078771691273825502400047189608387051520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4457211142669977332548261974205633418611557022759269992871408669199616057724349006722668857517296503630641918625011330621764183939818456 : Int) * 3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 - (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * 19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375) * (7326134392685491264960779952349160447993459362173462156073926300663807739849935300509349402263646659212158552700078771691273825502400047189608387051520000000000 : Int) = (-1707312688618083949983362237745119203468197175859808392585217300813233515140223377673928588197416327047971215430548514227936996066773607787345325889845771411709 : Int) * 19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 * 3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) = N3.frac (-1707312688618083949983362237745119203468197175859808392585217300813233515140223377673928588197416327047971215430548514227936996066773607787345325889845771411709) (7326134392685491264960779952349160447993459362173462156073926300663807739849935300509349402263646659212158552700078771691273825502400047189608387051520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7326134392685491264960779952349160447993459362173462156073926300663807739849935300509349402263646659212158552700078771691273825502400047189608387051520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1707312688618083949983362237745119203468197175859808392585217300813233515140223377673928588197416327047971215430548514227936996066773607787345325889845771411709 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7326134392685491264960779952349160447993459362173462156073926300663807739849935300509349402263646659212158552700078771691273825502400047189608387051520000000000) * (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 : Int) = (412542290467202491364581943713272460834756405320029854235467575101102374386747518093478053779898697614963353867673555029473661458628661588621677318739002593981168234391 : Int) * 7326134392685491264960779952349160447993459362173462156073926300663807739849935300509349402263646659212158552700078771691273825502400047189608387051520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogK : Rat) * L2.lo)) = N3.frac (412542290467202491364581943713272460834756405320029854235467575101102374386747518093478053779898697614963353867673555029473661458628661588621677318739002593981168234391) (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4457211142669977332548261974205633418611557022759269992871408669199616057724349006722668857517296503630641918625011330621764183939818456 : Int) * 3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 + (4647300312659394265308598811104792325004045405535428856210832790510528690474275489409664242558109889064041372977380383880157802064174086952996135027 : Int) * 19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375) * (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 : Int) = (-8536563442988179143038304514888806843496680448148952964004307069229529254309885257179208880220069021903577659593333660934182611888504567291314799536262942087951 : Int) * 19126038285582967231654633427387905407363910995288696095693981209603536746973624293362155190300087116886731489924017294760975006396484375 * 3330061087584314211345809069249618385451572437351573707306330136665367154477243318413340637392566663278253887590944896223306284319272748722549266841600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) = N3.frac (-8536563442988179143038304514888806843496680448148952964004307069229529254309885257179208880220069021903577659593333660934182611888504567291314799536262942087951) (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870943620829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8536563442988179143038304514888806843496680448148952964004307069229529254309885257179208880220069021903577659593333660934182611888504567291314799536262942087951 : Int) * 870943620829 + (1 : Int) * 36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000) * (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 : Int) = (-8536563442946120540061729665580853534549480732600501351693052152207071124021610972914665677243003259893252907929728187098377423891864936039067098441862942087951 : Int) * 36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 * 870943620829 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogUp - q11EdgeS001G006082P03LogDown) / q11EdgeS001G006082P03LogDown)) = N3.frac (-8536563442946120540061729665580853534549480732600501351693052152207071124021610972914665677243003259893252907929728187098377423891864936039067098441862942087951) (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8536563442946120540061729665580853534549480732600501351693052152207071124021610972914665677243003259893252907929728187098377423891864936039067098441862942087951 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000) * (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 : Int) = (412542290468611663336538417024518529149611023935479387592039537459313615336359287414392266095744183243397891594681864117690742923169715207904609635754529111974235459689 : Int) * 36630671963427456324803899761745802239967296810867310780369631503319038699249676502546747011318233296060792763500393858456369127512000235948041935257600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogUp - q11EdgeS001G006082P03LogDown) / q11EdgeS001G006082P03LogDown)) + ((q11EdgeS001G006082P03LogK : Rat) * L2.hi)) = N3.frac (412542290468611663336538417024518529149611023935479387592039537459313615336359287414392266095744183243397891594681864117690742923169715207904609635754529111974235459689) (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268012027924 : Int) * 357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 ≤ (412542290467202491364581943713272460834756405320029854235467575101102374386747518093478053779898697614963353867673555029473661458628661588621677318739002593981168234391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20917492411449857920995094474096870373562342112350038480492033661084951646734731972214941301932972496960628344753869528386607568401479444822631630920705685352314044416 rfl
  have hInt115 : (412542290467202491364581943713272460834756405320029854235467575101102374386747518093478053779898697614963353867673555029473661458628661588621677318739002593981168234391 : Int) * 1099511627776 < ((1268012027924 : Int)+1) * 357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336803913481396395250917989136701979626118290806276043359055148988515035650625390122968134980471649534883050986304664245601372192457897859357465393079294314647685955583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogK : Rat) * L2.lo))) = N3.frac (1268012027924) 1099511627776 := root129_rdn_cert (1268012027924 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268012027929 : Int)-1) * 357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 < (412542290468611663336538417024518529149611023935479387592039537459313615336359287414392266095744183243397891594681864117690742923169715207904609635754529111974235459689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139432837542242639101808019776800465039427613301893070881744439231269483743097947439619177193587371250574955283417357157966578240837064004279067599171403255752020721663 rfl
  have hInt119 : (412542290468611663336538417024518529149611023935479387592039537459313615336359287414392266095744183243397891594681864117690742923169715207904609635754529111974235459689 : Int) * 1099511627776 ≤ (1268012027929 : Int) * 357721405892846253171913083610798849999680632918626081839547182649599987297360122095183076282404622031843679331058533773987979760859377304180097024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218288568350603614070105063833998384960253019616733010957802743418330503554262174655563899088817250781268724047641176616021401520022313299901029424828596744247979278336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogUp - q11EdgeS001G006082P03LogDown) / q11EdgeS001G006082P03LogDown)) + ((q11EdgeS001G006082P03LogK : Rat) * L2.hi))) = N3.frac (1268012027929) 1099511627776 := root129_rup_cert (1268012027929 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082P03LogPositive.lo = N3.frac (317003006981) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G006082P03LogPositive.hi = N3.frac (1268012027929) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268012027924 : Int) * 274877906944 = (317003006981 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogK : Rat) * L2.lo))) = q11EdgeS001G006082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268012027929 : Int) * 1099511627776 = (1268012027929 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082P03LogY * q11EdgeS001G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P03LogY) * q11EdgeS001G006082P03LogP6) / ((1 : Rat) - (q11EdgeS001G006082P03LogY ^ 2))))) + ((q11EdgeS001G006082P03LogUp - q11EdgeS001G006082P03LogDown) / q11EdgeS001G006082P03LogDown)) + ((q11EdgeS001G006082P03LogK : Rat) * L2.hi))) = q11EdgeS001G006082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082P03LogValue : QI := ⟨((317003006981 : Rat) / 274877906944), ((1268012027929 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P03LogValue_exact : logI q11EdgeS001G006082P03LogArgument = q11EdgeS001G006082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P03LogArgument q11EdgeS001G006082P03LogK q11EdgeS001G006082P03LogPositive q11EdgeS001G006082P03LogValue q11EdgeS001G006082P03LogK_exact q11EdgeS001G006082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03LogArgument = N3.frac (4963354662585413434981980100883922720647281) (1566480893185861040297842094353364251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566480893185861040297842094353364251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566480893185861040297842094353364251562499 rfl
  have hInt7 : (0 : Int) * 1566480893185861040297842094353364251562500 < (4963354662585413434981980100883922720647281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4963354662585413434981980100883922720647280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P03LogPositive.lo = N3.frac (317003006981) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G006082P03LogPositive.hi = N3.frac (1268012027929) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P03LogValue.lo = N3.frac (317003006981) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G006082P03LogValue.hi = N3.frac (1268012027929) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317003006981 : Int) * 274877906944 = (317003006981 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G006082P03LogPositive.lo = q11EdgeS001G006082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1268012027929 : Int) * 1099511627776 = (1268012027929 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P03LogPositive.hi = q11EdgeS001G006082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P03AtanMagnitude : Rat := ((2225516389880312829159 : Rat) / 102134523837500000000)
def q11EdgeS001G006082P03AtanReduced : Rat := ((102134523837500000000 : Rat) / 2225516389880312829159)
def q11EdgeS001G006082P03AtanRatio : Rat := ((102134523837500000000 : Rat) / 2225516389880312829159)
def q11EdgeS001G006082P03AtanDown : Rat := ((25229671879 : Rat) / 549755813888)
def q11EdgeS001G006082P03AtanUp : Rat := ((50459343759 : Rat) / 1099511627776)
def q11EdgeS001G006082P03AtanIndex : Nat := 0
theorem q11EdgeS001G006082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P03AtanArgument = q11EdgeS001G006082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P03AtanArgument = N3.frac (2225516389880312829159) (102134523837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (102134523837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102134523837499999999 rfl
  have hInt5 : (0 : Int) * 102134523837500000000 ≤ (2225516389880312829159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225516389880312829159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P03AtanMagnitude = N3.frac (2225516389880312829159) (102134523837500000000) := rfl
  have hInt8 : (102134523837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102134523837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225516389880312829159 : Int) * 102134523837500000000 = (2225516389880312829159 : Int) * 102134523837500000000 := rfl
  have hBridge11 : q11EdgeS001G006082P03AtanArgument = q11EdgeS001G006082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P03AtanMagnitude = q11EdgeS001G006082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P03AtanMagnitude = N3.frac (2225516389880312829159) (102134523837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (102134523837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102134523837499999999 rfl
  have hInt5 : (1 : Int) * 102134523837500000000 < (2225516389880312829159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123381866042812829158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (102134523837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 102134523837500000000 * (2225516389880312829159 : Int) = (102134523837500000000 : Int) * 1 * (2225516389880312829159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P03AtanMagnitude) = N3.frac (102134523837500000000) (2225516389880312829159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P03AtanReduced = N3.frac (102134523837500000000) (2225516389880312829159) := rfl
  have hInt14 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (102134523837500000000 : Int) * 2225516389880312829159 = (102134523837500000000 : Int) * 2225516389880312829159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P03AtanMagnitude) = q11EdgeS001G006082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P03AtanIndex_exact : atIdx q11EdgeS001G006082P03AtanReduced = q11EdgeS001G006082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P03AtanReduced = N3.frac (102134523837500000000) (2225516389880312829159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2225516389880312829159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225516389880312829158 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (102134523837500000000 : Int) * 8 < (1 : Int) * 2225516389880312829159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408440199180312829158 rfl
  have hBridge13 : q11EdgeS001G006082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P03AtanIndex]
theorem q11EdgeS001G006082P03AtanRatio_exact : (q11EdgeS001G006082P03AtanReduced - (q11EdgeS001G006082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P03AtanReduced * ((q11EdgeS001G006082P03AtanIndex : Rat) / 4)) = q11EdgeS001G006082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P03AtanReduced = N3.frac (102134523837500000000) (2225516389880312829159) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((102134523837500000000 : Int) * 1 - (0 : Int) * 2225516389880312829159) * (2225516389880312829159 : Int) = (102134523837500000000 : Int) * 2225516389880312829159 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P03AtanReduced - ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (102134523837500000000) (2225516389880312829159) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102134523837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2225516389880312829159 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P03AtanReduced * ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P03AtanReduced * ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (102134523837500000000 : Int) * 1 * (2225516389880312829159 : Int) = (102134523837500000000 : Int) * 2225516389880312829159 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P03AtanReduced - ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P03AtanReduced * ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (102134523837500000000) (2225516389880312829159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P03AtanRatio = N3.frac (102134523837500000000) (2225516389880312829159) := rfl
  have hInt35 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2225516389880312829159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (102134523837500000000 : Int) * 2225516389880312829159 = (102134523837500000000 : Int) * 2225516389880312829159 := rfl
  have hBridge38 : ((q11EdgeS001G006082P03AtanReduced - ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P03AtanReduced * ((q11EdgeS001G006082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P03AtanDown_exact : rdn q11EdgeS001G006082P03AtanRatio = q11EdgeS001G006082P03AtanDown := by
  have hBridge1 : q11EdgeS001G006082P03AtanRatio = N3.frac (102134523837500000000) (2225516389880312829159) := rfl
  have hInt2 : 0 < (2225516389880312829159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50459343758 : Int) * 2225516389880312829159 ≤ (102134523837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662441587288492960478 rfl
  have hInt4 : (102134523837500000000 : Int) * 1099511627776 < ((50459343758 : Int)+1) * 2225516389880312829159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563074802591819868680 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P03AtanRatio) = N3.frac (50459343758) 1099511627776 := root129_rdn_cert (50459343758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50459343758 : Int) * 549755813888 = (25229671879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P03AtanRatio) = q11EdgeS001G006082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P03AtanUp_exact : rup q11EdgeS001G006082P03AtanRatio = q11EdgeS001G006082P03AtanUp := by
  have hBridge1 : q11EdgeS001G006082P03AtanRatio = N3.frac (102134523837500000000) (2225516389880312829159) := rfl
  have hInt2 : 0 < (2225516389880312829159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50459343759 : Int)-1) * 2225516389880312829159 < (102134523837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662441587288492960477 rfl
  have hInt4 : (102134523837500000000 : Int) * 1099511627776 ≤ (50459343759 : Int) * 2225516389880312829159 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1563074802591819868681 rfl
  have hBridge5 : (rup q11EdgeS001G006082P03AtanRatio) = N3.frac (50459343759) 1099511627776 := root129_rup_cert (50459343759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P03AtanUp = N3.frac (50459343759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50459343759 : Int) * 1099511627776 = (50459343759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P03AtanRatio) = q11EdgeS001G006082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P03AtanH0 : Rat := ((8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G006082P03AtanH1 : Rat := ((9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G006082P03AtanH2 : Rat := ((19102906815816341326232579373046556279177121652179113696537874898512464917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G006082P03AtanH3 : Rat := ((9028253546740254174369789997798109360080931732959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G006082P03AtanH4 : Rat := ((3318817176852132199926215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P03AtanP1 : Rat := ((636536343122003390641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082P03AtanP2 : Rat := ((405178516115132833239329959053900446390881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082P03AtanP3 : Rat := ((257910850959526373410327200691812612471266491223933933223144721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082P03AtanP4 : Rat := ((164169629921260957042829940577315655233367384511827174044273753528894236618639956161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082P03AtanP5 : Rat := ((104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082P03AtanP6 : Rat := ((66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082P03AtanH6_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 6 0 = q11EdgeS001G006082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P03AtanH5_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 5 1 = q11EdgeS001G006082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-636536343122003390641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH6)) = q11EdgeS001G006082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P03AtanDown ^ 2) 5 0 q11EdgeS001G006082P03AtanH6 q11EdgeS001G006082P03AtanH5 q11EdgeS001G006082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9404f808bf44c0dc : q11EdgeS001G006082P03AtanH4 = N3.frac (3318817176852132199926215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanH4_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 4 2 = q11EdgeS001G006082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH4 = N3.frac (3318817176852132199926215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9404f808bf44c0dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-636536343122003390641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-636536343122003390641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH5) = N3.frac (-636536343122003390641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-636536343122003390641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318817176852132199926215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH5)) = N3.frac (3318817176852132199926215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318817176852132199926215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318817176852132199926215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH5)) = q11EdgeS001G006082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P03AtanDown ^ 2) 4 1 q11EdgeS001G006082P03AtanH5 q11EdgeS001G006082P03AtanH4 q11EdgeS001G006082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cad418c38f30cf9e : q11EdgeS001G006082P03AtanH3 = N3.frac (9028253546740254174369789997798109360080931732959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanH3_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 3 3 = q11EdgeS001G006082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH3 = N3.frac (9028253546740254174369789997798109360080931732959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cad418c38f30cf9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P03AtanH4 = N3.frac (3318817176852132199926215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9404f808bf44c0dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-636536343122003390641 : Int) * (3318817176852132199926215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2112547749243947430787129233413117720021553815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH4) = N3.frac (-2112547749243947430787129233413117720021553815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2112547749243947430787129233413117720021553815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028253546740254174369789997798109360080931732959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH4)) = N3.frac (9028253546740254174369789997798109360080931732959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028253546740254174369789997798109360080931732959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028253546740254174369789997798109360080931732959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH4)) = q11EdgeS001G006082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P03AtanDown ^ 2) 3 2 q11EdgeS001G006082P03AtanH4 q11EdgeS001G006082P03AtanH3 q11EdgeS001G006082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8921974dd8d08c12 : q11EdgeS001G006082P03AtanH2 = N3.frac (19102906815816341326232579373046556279177121652179113696537874898512464917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanH2_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 2 4 = q11EdgeS001G006082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH2 = N3.frac (19102906815816341326232579373046556279177121652179113696537874898512464917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8921974dd8d08c12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P03AtanH3 = N3.frac (9028253546740254174369789997798109360080931732959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cad418c38f30cf9e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-636536343122003390641 : Int) * (9028253546740254174369789997798109360080931732959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5746811497420298507312775437071655003470483735439566874528449971836719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH3) = N3.frac (-5746811497420298507312775437071655003470483735439566874528449971836719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5746811497420298507312775437071655003470483735439566874528449971836719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19102906815816341326232579373046556279177121652179113696537874898512464917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH3)) = N3.frac (19102906815816341326232579373046556279177121652179113696537874898512464917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19102906815816341326232579373046556279177121652179113696537874898512464917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19102906815816341326232579373046556279177121652179113696537874898512464917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH3)) = q11EdgeS001G006082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P03AtanDown ^ 2) 2 3 q11EdgeS001G006082P03AtanH3 q11EdgeS001G006082P03AtanH2 q11EdgeS001G006082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36d64918142c57e9 : q11EdgeS001G006082P03AtanH1 = N3.frac (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanH1_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 1 5 = q11EdgeS001G006082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH1 = N3.frac (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36d64918142c57e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P03AtanH2 = N3.frac (19102906815816341326232579373046556279177121652179113696537874898512464917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8921974dd8d08c12
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-636536343122003390641 : Int) * (19102906815816341326232579373046556279177121652179113696537874898512464917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12159694447540127870068518569712033104761929937752448840336218386110484438678183018076558641797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH2) = N3.frac (-12159694447540127870068518569712033104761929937752448840336218386110484438678183018076558641797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12159694447540127870068518569712033104761929937752448840336218386110484438678183018076558641797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH2)) = N3.frac (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH2)) = q11EdgeS001G006082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P03AtanDown ^ 2) 1 4 q11EdgeS001G006082P03AtanH2 q11EdgeS001G006082P03AtanH1 q11EdgeS001G006082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c22b9a76175f74d : q11EdgeS001G006082P03AtanH0 = N3.frac (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanH0_exact : hsum (-q11EdgeS001G006082P03AtanDown ^ 2) 0 6 = q11EdgeS001G006082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge8 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (-636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P03AtanH0 = N3.frac (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c22b9a76175f74d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P03AtanH1 = N3.frac (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36d64918142c57e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-636536343122003390641 : Int) * (9624813065273753407935595819812446921450408864288552040569167910655544918985696173530834419529083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6126543311802235116420305711302173435435316123440810287648051149551449167987416544752145326896191590907964192509512203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH1) = N3.frac (-6126543311802235116420305711302173435435316123440810287648051149551449167987416544752145326896191590907964192509512203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6126543311802235116420305711302173435435316123440810287648051149551449167987416544752145326896191590907964192509512203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH1)) = N3.frac (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P03AtanDown ^ 2)) * q11EdgeS001G006082P03AtanH1)) = q11EdgeS001G006082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P03AtanDown ^ 2) 0 5 q11EdgeS001G006082P03AtanH1 q11EdgeS001G006082P03AtanH0 q11EdgeS001G006082P03AtanH1_exact hBridge33
theorem q11EdgeS001G006082P03AtanP0_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7cbe0ebb896b407a : q11EdgeS001G006082P03AtanP1 = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanP1_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP1 = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7cbe0ebb896b407a
  have hBridge2 : q11EdgeS001G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge10 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (636536343122003390641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03AtanP0 * (q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (636536343122003390641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (636536343122003390641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P03AtanP0 * (q11EdgeS001G006082P03AtanDown ^ 2)) = q11EdgeS001G006082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03AtanDown ^ 2) 0 q11EdgeS001G006082P03AtanP0 q11EdgeS001G006082P03AtanP1 q11EdgeS001G006082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c39725aac2d95c8 : q11EdgeS001G006082P03AtanP2 = N3.frac (405178516115132833239329959053900446390881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanP2_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP2 = N3.frac (405178516115132833239329959053900446390881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c39725aac2d95c8
  have hBridge2 : q11EdgeS001G006082P03AtanP1 = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7cbe0ebb896b407a
  have hBridge3 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge10 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (636536343122003390641 : Int) * (636536343122003390641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (405178516115132833239329959053900446390881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03AtanP1 * (q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (405178516115132833239329959053900446390881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405178516115132833239329959053900446390881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (405178516115132833239329959053900446390881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P03AtanP1 * (q11EdgeS001G006082P03AtanDown ^ 2)) = q11EdgeS001G006082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03AtanDown ^ 2) 1 q11EdgeS001G006082P03AtanP1 q11EdgeS001G006082P03AtanP2 q11EdgeS001G006082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3099c015c498f62 : q11EdgeS001G006082P03AtanP3 = N3.frac (257910850959526373410327200691812612471266491223933933223144721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanP3_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP3 = N3.frac (257910850959526373410327200691812612471266491223933933223144721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a3099c015c498f62
  have hBridge2 : q11EdgeS001G006082P03AtanP2 = N3.frac (405178516115132833239329959053900446390881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c39725aac2d95c8
  have hBridge3 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge10 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405178516115132833239329959053900446390881 : Int) * (636536343122003390641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (257910850959526373410327200691812612471266491223933933223144721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03AtanP2 * (q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (257910850959526373410327200691812612471266491223933933223144721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257910850959526373410327200691812612471266491223933933223144721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (257910850959526373410327200691812612471266491223933933223144721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P03AtanP2 * (q11EdgeS001G006082P03AtanDown ^ 2)) = q11EdgeS001G006082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03AtanDown ^ 2) 2 q11EdgeS001G006082P03AtanP2 q11EdgeS001G006082P03AtanP3 q11EdgeS001G006082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07ebe3c7cedd40a3 : q11EdgeS001G006082P03AtanP4 = N3.frac (164169629921260957042829940577315655233367384511827174044273753528894236618639956161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanP4_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP4 = N3.frac (164169629921260957042829940577315655233367384511827174044273753528894236618639956161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07ebe3c7cedd40a3
  have hBridge2 : q11EdgeS001G006082P03AtanP3 = N3.frac (257910850959526373410327200691812612471266491223933933223144721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a3099c015c498f62
  have hBridge3 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge10 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (257910850959526373410327200691812612471266491223933933223144721 : Int) * (636536343122003390641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (164169629921260957042829940577315655233367384511827174044273753528894236618639956161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03AtanP3 * (q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (164169629921260957042829940577315655233367384511827174044273753528894236618639956161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164169629921260957042829940577315655233367384511827174044273753528894236618639956161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (164169629921260957042829940577315655233367384511827174044273753528894236618639956161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P03AtanP3 * (q11EdgeS001G006082P03AtanDown ^ 2)) = q11EdgeS001G006082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03AtanDown ^ 2) 3 q11EdgeS001G006082P03AtanP3 q11EdgeS001G006082P03AtanP4 q11EdgeS001G006082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3feda0d5e4320b48 : q11EdgeS001G006082P03AtanP5 = N3.frac (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanP5_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP5 = N3.frac (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3feda0d5e4320b48
  have hBridge2 : q11EdgeS001G006082P03AtanP4 = N3.frac (164169629921260957042829940577315655233367384511827174044273753528894236618639956161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07ebe3c7cedd40a3
  have hBridge3 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge10 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164169629921260957042829940577315655233367384511827174044273753528894236618639956161 : Int) * (636536343122003390641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03AtanP4 * (q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P03AtanP4 * (q11EdgeS001G006082P03AtanDown ^ 2)) = q11EdgeS001G006082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03AtanDown ^ 2) 4 q11EdgeS001G006082P03AtanP4 q11EdgeS001G006082P03AtanP5 q11EdgeS001G006082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0e121011a243195 : q11EdgeS001G006082P03AtanP6 = N3.frac (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanP6_exact : (q11EdgeS001G006082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P03AtanP6 = N3.frac (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c0e121011a243195
  have hBridge2 : q11EdgeS001G006082P03AtanP5 = N3.frac (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3feda0d5e4320b48
  have hBridge3 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25229671879 : Int) * (25229671879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (636536343122003390641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P03AtanDown ^ 2) = (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanDown) := pow_two q11EdgeS001G006082P03AtanDown
  have hBridge10 : (q11EdgeS001G006082P03AtanDown ^ 2) = N3.frac (636536343122003390641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104499935881772079035395067359389717347281545461234706644631438961768308791934799159360676736641597689201 : Int) * (636536343122003390641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P03AtanP5 * (q11EdgeS001G006082P03AtanDown ^ 2)) = N3.frac (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P03AtanP5 * (q11EdgeS001G006082P03AtanDown ^ 2)) = q11EdgeS001G006082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P03AtanDown ^ 2) 5 q11EdgeS001G006082P03AtanP5 q11EdgeS001G006082P03AtanP6 q11EdgeS001G006082P03AtanP5_exact hBridge19
def q11EdgeS001G006082P03AtanSeries : QI := ⟨((865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Rat) / (45045 * 2 ^ 507)), ((865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G006082P03AtanShifted : QI := ⟨((865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Rat) / (45045 * 2 ^ 507)), ((865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G006082P03AtanPositive : QI := ⟨((548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G006082P03AtanValue : QI := ⟨((838342431117 : Rat) / 549755813888), ((419171215559 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_19437650189a0f92 : q11EdgeS001G006082P03AtanSeries.lo = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf7f798cf1501234 : q11EdgeS001G006082P03AtanSeries.hi = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanSeries_exact : atser q11EdgeS001G006082P03AtanRatio = q11EdgeS001G006082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P03AtanRatio q11EdgeS001G006082P03AtanDown q11EdgeS001G006082P03AtanUp q11EdgeS001G006082P03AtanH0 q11EdgeS001G006082P03AtanP6 q11EdgeS001G006082P03AtanSeries
    q11EdgeS001G006082P03AtanDown_exact q11EdgeS001G006082P03AtanUp_exact q11EdgeS001G006082P03AtanH0_exact q11EdgeS001G006082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03AtanDown = N3.frac (25229671879) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082P03AtanUp = N3.frac (50459343759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P03AtanH0 = N3.frac (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c22b9a76175f74d
  have hBridge7 : q11EdgeS001G006082P03AtanP6 = N3.frac (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c0e121011a243195
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25229671879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25229671879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25229671879 : Int) * (8731662350800637474998579626896545623979047664494976642796565494175979810879234008642475539356382700914369858937930003957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (220296976068917876438245229977654089171544686946109538941526336366193456111811548532907508080245086388421344817051489427304281625203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanH0) = N3.frac (220296976068917876438245229977654089171544686946109538941526336366193456111811548532907508080245086388421344817051489427304281625203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25229671879 : Int) * (66518007042667026048040635487066628260854387964161553082568715176503723904835491393015255479988375750475861053228952510167841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) = N3.frac (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) / (13 : Rat)) = N3.frac (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((220296976068917876438245229977654089171544686946109538941526336366193456111811548532907508080245086388421344817051489427304281625203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanH0) - ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) / (13 : Rat))) = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((220296976068917876438245229977654089171544686946109538941526336366193456111811548532907508080245086388421344817051489427304281625203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1678227491731500220244811324197334379232224628533162795620249678373796524540608069319503528201463370918666352482961825294408039647843239 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (865548782646407907442201012198709286434443951000660199811486020764034089934610793770374489709358616957570841687470483028154289031841812892237366402941222751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanH0) + ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) / (13 : Rat))) = N3.frac (865548782646407907442201012198709286434443951000660199811486020764034089934610793770374489709358616957570841687470483028154289031841812892237366402941222751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50459343759 : Int) * 549755813888 - (25229671879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082P03AtanUp - q11EdgeS001G006082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((865548782646407907442201012198709286434443951000660199811486020764034089934610793770374489709358616957570841687470483028154289031841812892237366402941222751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanH0) + ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P03AtanUp - q11EdgeS001G006082P03AtanDown)) = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P03AtanSeries.lo = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19437650189a0f92
  have hBridge52 : q11EdgeS001G006082P03AtanSeries.hi = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7f798cf1501234
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanH0) - ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) / (13 : Rat))) = q11EdgeS001G006082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanH0) + ((q11EdgeS001G006082P03AtanDown * q11EdgeS001G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P03AtanUp - q11EdgeS001G006082P03AtanDown)) = q11EdgeS001G006082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ddef2daeff37f7d : q11EdgeS001G006082P03AtanShifted.lo = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbbdfa39787e0865 : q11EdgeS001G006082P03AtanShifted.hi = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanShifted_exact : atanS q11EdgeS001G006082P03AtanReduced = q11EdgeS001G006082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P03AtanReduced q11EdgeS001G006082P03AtanRatio q11EdgeS001G006082P03AtanIndex q11EdgeS001G006082P03AtanSeries q11EdgeS001G006082P03AtanShifted
    q11EdgeS001G006082P03AtanIndex_exact q11EdgeS001G006082P03AtanRatio_exact q11EdgeS001G006082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03AtanSeries.lo = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19437650189a0f92
  have hBridge5 : q11EdgeS001G006082P03AtanSeries.hi = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7f798cf1501234
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P03AtanSeries.lo) = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P03AtanSeries.hi) = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P03AtanShifted.lo = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ddef2daeff37f7d
  have hBridge17 : q11EdgeS001G006082P03AtanShifted.hi = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbbdfa39787e0865
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P03AtanSeries.lo) = q11EdgeS001G006082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P03AtanSeries.hi) = q11EdgeS001G006082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_68f72d1bbc7234fe : q11EdgeS001G006082P03AtanPositive.lo = N3.frac (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72b9e6a391152a61 : q11EdgeS001G006082P03AtanPositive.hi = N3.frac (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P03AtanPositive_exact : atanP q11EdgeS001G006082P03AtanMagnitude = q11EdgeS001G006082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P03AtanMagnitude q11EdgeS001G006082P03AtanReduced q11EdgeS001G006082P03AtanShifted q11EdgeS001G006082P03AtanPositive
    q11EdgeS001G006082P03AtanReduced_exact q11EdgeS001G006082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03AtanMagnitude = N3.frac (2225516389880312829159) (102134523837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102134523837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102134523837499999999 rfl
  have hInt7 : (1 : Int) * 102134523837500000000 < (2225516389880312829159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123381866042812829158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P03AtanShifted.lo = N3.frac (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ddef2daeff37f7d
  have hBridge24 : q11EdgeS001G006082P03AtanShifted.hi = N3.frac (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbbdfa39787e0865
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (865548782663573332667907051024708315635619875834943110375004529735036375731281310124761250251145627261830484734454663217651818490865916171592046677797404511 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P03AtanShifted.hi) = N3.frac (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (865548782646407895812084494499412760137901474313132951732169345029215916286280522639964574642944696573411391251329322561796466324916363601989651643387576481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P03AtanShifted.lo) = N3.frac (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P03AtanPositive.lo = N3.frac (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68f72d1bbc7234fe
  have hBridge46 : q11EdgeS001G006082P03AtanPositive.hi = N3.frac (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72b9e6a391152a61
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P03AtanShifted.hi) = q11EdgeS001G006082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P03AtanShifted.lo) = q11EdgeS001G006082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P03AtanValue_exact : atanI q11EdgeS001G006082P03AtanArgument = q11EdgeS001G006082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P03AtanArgument q11EdgeS001G006082P03AtanMagnitude q11EdgeS001G006082P03AtanPositive q11EdgeS001G006082P03AtanValue
    q11EdgeS001G006082P03AtanMagnitude_exact q11EdgeS001G006082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03AtanArgument = N3.frac (2225516389880312829159) (102134523837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102134523837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102134523837499999999 rfl
  have hInt7 : (0 : Int) * 102134523837500000000 ≤ (2225516389880312829159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225516389880312829159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P03AtanPositive.lo = N3.frac (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68f72d1bbc7234fe
  have hBridge10 : q11EdgeS001G006082P03AtanPositive.hi = N3.frac (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72b9e6a391152a61
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676684862234 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 312573655157685229749075604497979358562974189324519321450607952905419560678667911406910849258455351169124462813646364709254917084076583702308001470966865742201263275114496 rfl
  have hInt13 : (548954174609486822847318511822567018685036737937887628244807373970144530899527298073086821800321773197958294916969247772740203424407790488233581189247698287823881096976221 : Int) * 1099511627776 < ((1676684862234 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47411403271713477611139556375065572617686555216520359804945903725172106457681125030386273077531838183565211714004864291258245320975680775443911432508334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P03AtanPositive.lo) = N3.frac (1676684862234) 1099511627776 := root129_rdn_cert (1676684862234 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676684862236 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 312573901037945170853959905169148056830562310785041536764575207798361890017163926675855176827571422866676943102373569782423348985298162413044797106636607210190240871350271 rfl
  have hInt17 : (548954174609814227574304261633400222005348372853310328155586531893323904939140195901710908134511989500758242852469781189898842077310892530330919245429030854070978063837347 : Int) * 1099511627776 ≤ (1676684862236 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47411157391453536506255255703896874350098433755998144490978648832229777119185109761441945508415766486012731425277659218089813419754102064707115796838592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G006082P03AtanPositive.hi) = N3.frac (1676684862236) 1099511627776 := root129_rup_cert (1676684862236 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P03AtanValue.lo = N3.frac (838342431117) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G006082P03AtanValue.hi = N3.frac (419171215559) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676684862234 : Int) * 549755813888 = (838342431117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P03AtanPositive.lo) = q11EdgeS001G006082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676684862236 : Int) * 274877906944 = (419171215559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P03AtanPositive.hi) = q11EdgeS001G006082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P03 : EV := ⟨⟨((-690914783821 : Rat) / 1099511627776), ((-690914783815 : Rat) / 1099511627776)⟩, ⟨((317003006981 : Rat) / 549755813888), ((1268012027929 : Rat) / 2199023255552)⟩, ⟨((838342431117 : Rat) / 549755813888), ((419171215559 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G006082P03AtU_exact : edge q11EdgeS001G006082P03U q11EdgeS001G006082Y = q11EdgeS001G006082P03 := by
  refine q11Edge082_exact q11EdgeS001G006082P03U q11EdgeS001G006082Y q11EdgeS001G006082P03LogArgument q11EdgeS001G006082P03AtanArgument q11EdgeS001G006082P03LogValue q11EdgeS001G006082P03AtanValue q11EdgeS001G006082P03
    q11EdgeS001G006082P03LogArgument_exact q11EdgeS001G006082P03AtanArgument_exact q11EdgeS001G006082P03LogValue_exact q11EdgeS001G006082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P03U = N3.frac (2225516389880312829159) (1251591344323641861250) := rfl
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
  have hInt17 : 0 < (1251591344323641861250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251591344323641861249 rfl
  have hInt18 : (0 : Int) * 1251591344323641861250 ≤ (2225516389880312829159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225516389880312829159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P03LogValue.lo = N3.frac (317003006981) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G006082P03LogValue.hi = N3.frac (1268012027929) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317003006981 : Int) * (549755813888 : Int) = (317003006981 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) = N3.frac (317003006981) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1268012027929 : Int) * (2199023255552 : Int) = (1268012027929 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) = N3.frac (1268012027929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P03AtanValue.lo = N3.frac (838342431117) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G006082P03AtanValue.hi = N3.frac (419171215559) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317003006981 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232752806907 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) - (1 : Rat)) = N3.frac (-232752806907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225516389880312829159 : Int) * (-232752806907 : Int) * (688069618153819780311720919040000 : Int) = (-517995186562176180765999606201213 : Int) * 1251591344323641861250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) - (1 : Rat))) = N3.frac (-517995186562176180765999606201213) (688069618153819780311720919040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300435113461373626948255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (838342431117 : Int) * (4300435113461373626948255744 : Int) = (535148156343168364071796875 : Int) * 1001273075458913489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.lo) = N3.frac (535148156343168364071796875) (4300435113461373626948255744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300435113461373626948255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517995186562176180765999606201213 : Int) * 4300435113461373626948255744 + (535148156343168364071796875 : Int) * 688069618153819780311720919040000) * (688069618153819780311720919040000 : Int) = (-432371481547269242514512106201213 : Int) * 688069618153819780311720919040000 * 4300435113461373626948255744 := rfl
  have hBridge57 : ((q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.lo)) = N3.frac (-432371481547269242514512106201213) (688069618153819780311720919040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1268012027929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931011227623 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) - (1 : Rat)) = N3.frac (-931011227623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251591344323641861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2752278472615279121246883676160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225516389880312829159 : Int) * (-931011227623 : Int) * (2752278472615279121246883676160000 : Int) = (-2071980746237577141114596860659057 : Int) * 1251591344323641861250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2071980746237577141114596860659057) (2752278472615279121246883676160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150217556730686813474127872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (419171215559 : Int) * (2150217556730686813474127872 : Int) = (267574078171903352422890625 : Int) * 1001273075458913489 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.hi) = N3.frac (267574078171903352422890625) (2150217556730686813474127872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2752278472615279121246883676160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150217556730686813474127872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2752278472615279121246883676160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2071980746237577141114596860659057 : Int) * 2150217556730686813474127872 + (267574078171903352422890625 : Int) * 2752278472615279121246883676160000) * (2752278472615279121246883676160000 : Int) = (-1729485926177540850013296860659057 : Int) * 2752278472615279121246883676160000 * 2150217556730686813474127872 := rfl
  have hBridge77 : ((q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.hi)) = N3.frac (-1729485926177540850013296860659057) (2752278472615279121246883676160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688069618153819780311720919040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-690914783821 : Int) * 688069618153819780311720919040000 ≤ (-432371481547269242514512106201213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585658714596661579251153436147712 rfl
  have hInt80 : (-432371481547269242514512106201213 : Int) * 1099511627776 < ((-690914783821 : Int)+1) * 688069618153819780311720919040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102410903557158201060567482892287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.lo))) = N3.frac (-690914783821) 1099511627776 := root129_rdn_cert (-690914783821 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2752278472615279121246883676160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-690914783815 : Int)-1) * 2752278472615279121246883676160000 < (-1729485926177540850013296860659057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265340623934384970235334799392767 rfl
  have hInt84 : (-1729485926177540850013296860659057 : Int) * 1099511627776 ≤ (-690914783815 : Int) * 2752278472615279121246883676160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1486937848680894151011548876767232 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.hi))) = N3.frac (-690914783815) 1099511627776 := root129_rup_cert (-690914783815 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P03.g.lo = N3.frac (-690914783821) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-690914783821 : Int) * 1099511627776 = (-690914783821 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.lo))) = q11EdgeS001G006082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P03.g.hi = N3.frac (-690914783815) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-690914783815 : Int) * 1099511627776 = (-690914783815 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P03AtanValue.hi))) = q11EdgeS001G006082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P03.l.lo = N3.frac (317003006981) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317003006981 : Int) * 549755813888 = (317003006981 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.lo) = q11EdgeS001G006082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P03.l.hi = N3.frac (1268012027929) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1268012027929 : Int) * 2199023255552 = (1268012027929 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P03LogValue.hi) = q11EdgeS001G006082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P03.a.lo = N3.frac (838342431117) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838342431117 : Int) * 549755813888 = (838342431117 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G006082P03AtanValue.lo = q11EdgeS001G006082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P03.a.hi = N3.frac (419171215559) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419171215559 : Int) * 274877906944 = (419171215559 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G006082P03AtanValue.hi = q11EdgeS001G006082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P03_exact : edge (q11EdgeS001G006082X - pinnedEdge 3) q11EdgeS001G006082Y = q11EdgeS001G006082P03 := by
  rw [q11EdgeS001G006082P03U_exact]
  exact q11EdgeS001G006082P03AtU_exact

end Li2Lean.P0.Q11Data
end
