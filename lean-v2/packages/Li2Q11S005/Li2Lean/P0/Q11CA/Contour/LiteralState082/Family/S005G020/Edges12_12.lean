/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G020.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G020082F03U : Rat := ((91751993112095718130101 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082F03LogArgument : Rat := ((8905454130959638996406972605689054031962270201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082F03AtanArgument : Rat := ((30583997704031906043367 : Rat) / 7356221032550000000000)
theorem q11EdgeS005G020082F03U_exact : q11EdgeS005G020082X + frequencyEdge 3 = q11EdgeS005G020082F03U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 2 + (7 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (91751993112095718130101 : Int) * 23574241182188703245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X + frequencyEdge 3) = N3.frac (91751993112095718130101) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082F03U = N3.frac (91751993112095718130101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91751993112095718130101 : Int) * 23574241182188703245000 = (91751993112095718130101 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X + frequencyEdge 3) = q11EdgeS005G020082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082F03LogArgument_exact : q11EdgeS005G020082F03U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082F03LogArgument := by
  have hBridge1 : q11EdgeS005G020082F03U = N3.frac (91751993112095718130101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91751993112095718130101 : Int) * (91751993112095718130101 : Int) * (555744847316001828742947680094673530025000000 : Int) = (8418428240042060102971450105689054031962270201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03U * q11EdgeS005G020082F03U) = N3.frac (8418428240042060102971450105689054031962270201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03U ^ 2) = (q11EdgeS005G020082F03U * q11EdgeS005G020082F03U) := pow_two q11EdgeS005G020082F03U
  have hBridge8 : (q11EdgeS005G020082F03U ^ 2) = N3.frac (8418428240042060102971450105689054031962270201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * (4413732619530000000 : Int) * (22229793892640073149717907203786941201 : Int) = (19481035636703155737420900000000000000 : Int) * 4714848236437740649 * 4714848236437740649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G020082Y * q11EdgeS005G020082Y) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G020082Y ^ 2) = (q11EdgeS005G020082Y * q11EdgeS005G020082Y) := pow_two q11EdgeS005G020082Y
  have hBridge16 : (q11EdgeS005G020082Y ^ 2) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := hBridge15.trans hBridge14
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((8418428240042060102971450105689054031962270201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (8905454130959638996406972605689054031962270201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082F03U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (8905454130959638996406972605689054031962270201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082F03LogArgument = N3.frac (8905454130959638996406972605689054031962270201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8905454130959638996406972605689054031962270201 : Int) * 555744847316001828742947680094673530025000000 = (8905454130959638996406972605689054031962270201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082F03U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082F03AtanArgument_exact : q11EdgeS005G020082F03U / q11EdgeS005G020082Y = q11EdgeS005G020082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G020082F03U = N3.frac (91751993112095718130101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (91751993112095718130101 : Int) * 4714848236437740649 * (7356221032550000000000 : Int) = (30583997704031906043367 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03U / q11EdgeS005G020082Y) = N3.frac (30583997704031906043367) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082F03AtanArgument = N3.frac (30583997704031906043367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30583997704031906043367 : Int) * 7356221032550000000000 = (30583997704031906043367 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F03U / q11EdgeS005G020082Y) = q11EdgeS005G020082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082F03LogK : Int := 4
def q11EdgeS005G020082F03LogDown : Rat := ((1101185464753 : Rat) / 1099511627776)
def q11EdgeS005G020082F03LogUp : Rat := ((550592732377 : Rat) / 549755813888)
def q11EdgeS005G020082F03LogY : Rat := ((1673836977 : Rat) / 2200697092529)
theorem q11EdgeS005G020082F03LogK_exact : logRed q11EdgeS005G020082F03LogArgument = q11EdgeS005G020082F03LogK := by
  have hBridge1 : q11EdgeS005G020082F03LogArgument = N3.frac (8905454130959638996406972605689054031962270201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-110292573428489935094899362292388290387230199 : Int) * 8905454130959638996406972605689054031962270201 + (1767367629941197823662149327390773981766501217 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082F03LogArgument.num = (8905454130959638996406972605689054031962270201 : Int) ∧ q11EdgeS005G020082F03LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-110292573428489935094899362292388290387230199) (1767367629941197823662149327390773981766501217) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 8905454130959638996406972605689054031962270201 := by decide +kernel
  have hInt6 : (8905454130959638996406972605689054031962270201 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8905454130959638996406972605689054031962270201 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8891917557056029259887162881514776480400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8905454130959638996406972605689054031962270201 : Int) * 1 * (8891917557056029259887162881514776480400000000 : Int) = (8905454130959638996406972605689054031962270201 : Int) * 555744847316001828742947680094673530025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F03LogArgument / pow2z (4 : Int)) = N3.frac (8905454130959638996406972605689054031962270201) (8891917557056029259887162881514776480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (8891917557056029259887162881514776480400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8905454130959638996406972605689054031962270201 : Int) * 3 ≤ (4 : Int) * 8891917557056029259887162881514776480400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8891917557056029259887162881514776480400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8891917557056029259887162881514776480400000000 ≤ (8905454130959638996406972605689054031962270201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8905454130959638996406972605689054031962270201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G020082F03LogDown_exact : rdn (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK) = q11EdgeS005G020082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogArgument = N3.frac (8905454130959638996406972605689054031962270201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8891917557056029259887162881514776480400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8905454130959638996406972605689054031962270201 : Int) * 1 * (8891917557056029259887162881514776480400000000 : Int) = (8905454130959638996406972605689054031962270201 : Int) * 555744847316001828742947680094673530025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK) = N3.frac (8905454130959638996406972605689054031962270201) (8891917557056029259887162881514776480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8891917557056029259887162881514776480400000000 : Nat) := by decide +kernel
  have hInt17 : (1101185464753 : Int) * 8891917557056029259887162881514776480400000000 ≤ (8905454130959638996406972605689054031962270201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8905454130959638996406972605689054031962270201 : Int) * 1099511627776 < ((1101185464753 : Int)+1) * 8891917557056029259887162881514776480400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK)) = N3.frac (1101185464753) 1099511627776 := root129_rdn_cert (1101185464753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F03LogDown = N3.frac (1101185464753) (1099511627776) := by simp only [q11EdgeS005G020082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1101185464753 : Int) * 1099511627776 = (1101185464753 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK)) = q11EdgeS005G020082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F03LogUp_exact : rup (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK) = q11EdgeS005G020082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogArgument = N3.frac (8905454130959638996406972605689054031962270201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8891917557056029259887162881514776480400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8905454130959638996406972605689054031962270201 : Int) * 1 * (8891917557056029259887162881514776480400000000 : Int) = (8905454130959638996406972605689054031962270201 : Int) * 555744847316001828742947680094673530025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK) = N3.frac (8905454130959638996406972605689054031962270201) (8891917557056029259887162881514776480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8891917557056029259887162881514776480400000000 : Nat) := by decide +kernel
  have hInt17 : ((1101185464754 : Int)-1) * 8891917557056029259887162881514776480400000000 < (8905454130959638996406972605689054031962270201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8905454130959638996406972605689054031962270201 : Int) * 1099511627776 ≤ (1101185464754 : Int) * 8891917557056029259887162881514776480400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK)) = N3.frac (1101185464754) 1099511627776 := root129_rup_cert (1101185464754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F03LogUp = N3.frac (550592732377) (549755813888) := by simp only [q11EdgeS005G020082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1101185464754 : Int) * 549755813888 = (550592732377 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082F03LogArgument / pow2z q11EdgeS005G020082F03LogK)) = q11EdgeS005G020082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F03LogY_exact : logCoordinate q11EdgeS005G020082F03LogDown = q11EdgeS005G020082F03LogY := by
  have hBridge1 : q11EdgeS005G020082F03LogDown = N3.frac (1101185464753) (1099511627776) := by simp only [q11EdgeS005G020082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1101185464753 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1673836977 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082F03LogDown - (1 : Rat)) = N3.frac (1673836977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1101185464753 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2200697092529 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F03LogDown + (1 : Rat)) = N3.frac (2200697092529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1673836977 : Int) * 1099511627776 * (2200697092529 : Int) = (1673836977 : Int) * 1099511627776 * (2200697092529 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082F03LogDown - (1 : Rat)) / (q11EdgeS005G020082F03LogDown + (1 : Rat))) = N3.frac (1673836977) (2200697092529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082F03LogDown = ((q11EdgeS005G020082F03LogDown - (1 : Rat)) / (q11EdgeS005G020082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082F03LogDown = N3.frac (1673836977) (2200697092529) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1673836977 : Int) * 2200697092529 = (1673836977 : Int) * 2200697092529 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082F03LogDown = q11EdgeS005G020082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082F03LogH0 : Rat := ((1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012 : Rat) / 1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385)
def q11EdgeS005G020082F03LogH1 : Rat := ((211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289 : Rat) / 635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955)
def q11EdgeS005G020082F03LogH2 : Rat := ((8746866995364600136983849354030110593463585560428669917140989678857692368992 : Rat) / 43734316905069949859544619384272114391604204077833942711448165602144043303585)
def q11EdgeS005G020082F03LogH3 : Rat := ((258008467565896897494624041885293399210699352216695 : Rat) / 1806058460330408476004038830870494928890605348570637)
def q11EdgeS005G020082F03LogH4 : Rat := ((53273769839293564016261012 : Rat) / 479463701613493804773968259)
def q11EdgeS005G020082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F03LogP1 : Rat := ((2801730225572498529 : Rat) / 4843067693065593987615841)
def q11EdgeS005G020082F03LogP2 : Rat := ((7849692256886523490262432615707163841 : Rat) / 23455304679615694493558945855460973102475394137281)
def q11EdgeS005G020082F03LogP3 : Rat := ((21992720057561374528010975459551759178810767818734489889 : Rat) / 113595628324857012622193816582524972445725205396971279769995235330244268321)
def q11EdgeS005G020082F03LogP4 : Rat := ((61617668527824242689336141321263781389643788882437154117554229128017873281 : Rat) / 550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961)
def q11EdgeS005G020082F03LogP5 : Rat := ((172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649 : Rat) / 2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201)
def q11EdgeS005G020082F03LogP6 : Rat := ((483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321 : Rat) / 12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041)
theorem q11EdgeS005G020082F03LogH6_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 6 0 = q11EdgeS005G020082F03LogH6 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082F03LogH5_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 5 1 = q11EdgeS005G020082F03LogH5 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2801730225572498529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4843067693065593987615841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH6)) = q11EdgeS005G020082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 5 0 q11EdgeS005G020082F03LogH6 q11EdgeS005G020082F03LogH5 q11EdgeS005G020082F03LogH6_exact hBridge32
theorem q11EdgeS005G020082F03LogH4_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 4 2 = q11EdgeS005G020082F03LogH4 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH4 = N3.frac (53273769839293564016261012) (479463701613493804773968259) := by simp only [q11EdgeS005G020082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53273744623721533863774251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2801730225572498529 : Int) * (1 : Int) * (53273744623721533863774251 : Int) = (2801730225572498529 : Int) * 4843067693065593987615841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH5) = N3.frac (2801730225572498529) (53273744623721533863774251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53273744623721533863774251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (479463701613493804773968259 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53273744623721533863774251 + (2801730225572498529 : Int) * 9) * (479463701613493804773968259 : Int) = (53273769839293564016261012 : Int) * 9 * 53273744623721533863774251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH5)) = N3.frac (53273769839293564016261012) (479463701613493804773968259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (479463701613493804773968259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (479463701613493804773968259 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53273769839293564016261012 : Int) * 479463701613493804773968259 = (53273769839293564016261012 : Int) * 479463701613493804773968259 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH5)) = q11EdgeS005G020082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 4 1 q11EdgeS005G020082F03LogH5 q11EdgeS005G020082F03LogH4 q11EdgeS005G020082F03LogH5_exact hBridge32
theorem q11EdgeS005G020082F03LogH3_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 3 3 = q11EdgeS005G020082F03LogH3 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH3 = N3.frac (258008467565896897494624041885293399210699352216695) (1806058460330408476004038830870494928890605348570637) := by simp only [q11EdgeS005G020082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F03LogH4 = N3.frac (53273769839293564016261012) (479463701613493804773968259) := by simp only [q11EdgeS005G020082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (479463701613493804773968259 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (258008351475772639429148404410070704127229335510091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2801730225572498529 : Int) * (53273769839293564016261012 : Int) * (258008351475772639429148404410070704127229335510091 : Int) = (16584303465437925091067888956440495716672372 : Int) * 4843067693065593987615841 * 479463701613493804773968259 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH4) = N3.frac (16584303465437925091067888956440495716672372) (258008351475772639429148404410070704127229335510091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (258008351475772639429148404410070704127229335510091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1806058460330408476004038830870494928890605348570637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 258008351475772639429148404410070704127229335510091 + (16584303465437925091067888956440495716672372 : Int) * 7) * (1806058460330408476004038830870494928890605348570637 : Int) = (258008467565896897494624041885293399210699352216695 : Int) * 7 * 258008351475772639429148404410070704127229335510091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH4)) = N3.frac (258008467565896897494624041885293399210699352216695) (1806058460330408476004038830870494928890605348570637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1806058460330408476004038830870494928890605348570637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1806058460330408476004038830870494928890605348570637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (258008467565896897494624041885293399210699352216695 : Int) * 1806058460330408476004038830870494928890605348570637 = (258008467565896897494624041885293399210699352216695 : Int) * 1806058460330408476004038830870494928890605348570637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH4)) = q11EdgeS005G020082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 3 2 q11EdgeS005G020082F03LogH4 q11EdgeS005G020082F03LogH3 q11EdgeS005G020082F03LogH4_exact hBridge32
theorem q11EdgeS005G020082F03LogH2_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 2 4 = q11EdgeS005G020082F03LogH2 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH2 = N3.frac (8746866995364600136983849354030110593463585560428669917140989678857692368992) (43734316905069949859544619384272114391604204077833942711448165602144043303585) := by simp only [q11EdgeS005G020082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F03LogH3 = N3.frac (258008467565896897494624041885293399210699352216695) (1806058460330408476004038830870494928890605348570637) := by simp only [q11EdgeS005G020082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1806058460330408476004038830870494928890605348570637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8746863381013989971908923876854422878320840815566788542289633120428808660717 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2801730225572498529 : Int) * (258008467565896897494624041885293399210699352216695 : Int) * (8746863381013989971908923876854422878320840815566788542289633120428808660717 : Int) = (722870122033014985095435137543028548948972376274970271311685776741655 : Int) * 4843067693065593987615841 * 1806058460330408476004038830870494928890605348570637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH3) = N3.frac (722870122033014985095435137543028548948972376274970271311685776741655) (8746863381013989971908923876854422878320840815566788542289633120428808660717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8746863381013989971908923876854422878320840815566788542289633120428808660717 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43734316905069949859544619384272114391604204077833942711448165602144043303585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8746863381013989971908923876854422878320840815566788542289633120428808660717 + (722870122033014985095435137543028548948972376274970271311685776741655 : Int) * 5) * (43734316905069949859544619384272114391604204077833942711448165602144043303585 : Int) = (8746866995364600136983849354030110593463585560428669917140989678857692368992 : Int) * 5 * 8746863381013989971908923876854422878320840815566788542289633120428808660717 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH3)) = N3.frac (8746866995364600136983849354030110593463585560428669917140989678857692368992) (43734316905069949859544619384272114391604204077833942711448165602144043303585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43734316905069949859544619384272114391604204077833942711448165602144043303585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43734316905069949859544619384272114391604204077833942711448165602144043303585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8746866995364600136983849354030110593463585560428669917140989678857692368992 : Int) * 43734316905069949859544619384272114391604204077833942711448165602144043303585 = (8746866995364600136983849354030110593463585560428669917140989678857692368992 : Int) * 43734316905069949859544619384272114391604204077833942711448165602144043303585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH3)) = q11EdgeS005G020082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 2 3 q11EdgeS005G020082F03LogH3 q11EdgeS005G020082F03LogH2 q11EdgeS005G020082F03LogH3_exact hBridge32
theorem q11EdgeS005G020082F03LogH1_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 1 5 = q11EdgeS005G020082F03LogH1 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH1 = N3.frac (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289) (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955) := by simp only [q11EdgeS005G020082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F03LogH2 = N3.frac (8746866995364600136983849354030110593463585560428669917140989678857692368992) (43734316905069949859544619384272114391604204077833942711448165602144043303585) := by simp only [q11EdgeS005G020082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43734316905069949859544619384272114391604204077833942711448165602144043303585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211808257281236730311348857814262634112042382234431347635094143341728516495027337880577781315518089985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2801730225572498529 : Int) * (8746866995364600136983849354030110593463585560428669917140989678857692368992 : Int) * (211808257281236730311348857814262634112042382234431347635094143341728516495027337880577781315518089985 : Int) = (24506361639975503587031674469129338661739453637991788211813210506658408660706950464782445212768 : Int) * 4843067693065593987615841 * 43734316905069949859544619384272114391604204077833942711448165602144043303585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH2) = N3.frac (24506361639975503587031674469129338661739453637991788211813210506658408660706950464782445212768) (211808257281236730311348857814262634112042382234431347635094143341728516495027337880577781315518089985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (211808257281236730311348857814262634112042382234431347635094143341728516495027337880577781315518089985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 211808257281236730311348857814262634112042382234431347635094143341728516495027337880577781315518089985 + (24506361639975503587031674469129338661739453637991788211813210506658408660706950464782445212768 : Int) * 3) * (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 : Int) = (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289 : Int) * 3 * 211808257281236730311348857814262634112042382234431347635094143341728516495027337880577781315518089985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH2)) = N3.frac (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289) (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289 : Int) * 635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 = (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289 : Int) * 635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH2)) = q11EdgeS005G020082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 1 4 q11EdgeS005G020082F03LogH2 q11EdgeS005G020082F03LogH1 q11EdgeS005G020082F03LogH2_exact hBridge32
theorem q11EdgeS005G020082F03LogH0_exact : hsum (q11EdgeS005G020082F03LogY ^ 2) 0 6 = q11EdgeS005G020082F03LogH0 := by
  have hBridge1 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge8 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F03LogH0 = N3.frac (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012) (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385) := by simp only [q11EdgeS005G020082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F03LogH1 = N3.frac (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289) (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955) := by simp only [q11EdgeS005G020082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2801730225572498529 : Int) * (211808330800321650237859618909286041500058367452792261610458778781360036470253320001429175662853728289 : Int) * (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) = (197809934143773188335473090364385122525128236851886902926998194447631967551092024517735847536545393755298398137539395627 : Int) * 4843067693065593987615841 * 635424771843710190934046573442787902336127146703294042905282430025185549485082013641733343946554269955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH1) = N3.frac (197809934143773188335473090364385122525128236851886902926998194447631967551092024517735847536545393755298398137539395627) (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 + (197809934143773188335473090364385122525128236851886902926998194447631967551092024517735847536545393755298398137539395627 : Int) * 1) * (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) = (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012 : Int) * 1 * 1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH1)) = N3.frac (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012) (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012 : Int) * 1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 = (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012 : Int) * 1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F03LogY ^ 2) * q11EdgeS005G020082F03LogH1)) = q11EdgeS005G020082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 0 5 q11EdgeS005G020082F03LogH1 q11EdgeS005G020082F03LogH0 q11EdgeS005G020082F03LogH1_exact hBridge32
theorem q11EdgeS005G020082F03LogP0_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F03LogP0 := by
  have hBridge1 : q11EdgeS005G020082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082F03LogP1_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F03LogP1 := by
  have hBridge1 : q11EdgeS005G020082F03LogP1 = N3.frac (2801730225572498529) (4843067693065593987615841) := by simp only [q11EdgeS005G020082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge10 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2801730225572498529 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 1 * 4843067693065593987615841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogP0 * (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2801730225572498529 : Int) * 4843067693065593987615841 = (2801730225572498529 : Int) * 4843067693065593987615841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F03LogP0 * (q11EdgeS005G020082F03LogY ^ 2)) = q11EdgeS005G020082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 0 q11EdgeS005G020082F03LogP0 q11EdgeS005G020082F03LogP1 q11EdgeS005G020082F03LogP0_exact hBridge19
theorem q11EdgeS005G020082F03LogP2_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F03LogP2 := by
  have hBridge1 : q11EdgeS005G020082F03LogP2 = N3.frac (7849692256886523490262432615707163841) (23455304679615694493558945855460973102475394137281) := by simp only [q11EdgeS005G020082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F03LogP1 = N3.frac (2801730225572498529) (4843067693065593987615841) := by simp only [q11EdgeS005G020082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge10 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge9.trans hBridge8
  have hInt11 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23455304679615694493558945855460973102475394137281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2801730225572498529 : Int) * (2801730225572498529 : Int) * (23455304679615694493558945855460973102475394137281 : Int) = (7849692256886523490262432615707163841 : Int) * 4843067693065593987615841 * 4843067693065593987615841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogP1 * (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (7849692256886523490262432615707163841) (23455304679615694493558945855460973102475394137281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23455304679615694493558945855460973102475394137281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23455304679615694493558945855460973102475394137281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7849692256886523490262432615707163841 : Int) * 23455304679615694493558945855460973102475394137281 = (7849692256886523490262432615707163841 : Int) * 23455304679615694493558945855460973102475394137281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F03LogP1 * (q11EdgeS005G020082F03LogY ^ 2)) = q11EdgeS005G020082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 1 q11EdgeS005G020082F03LogP1 q11EdgeS005G020082F03LogP2 q11EdgeS005G020082F03LogP1_exact hBridge19
theorem q11EdgeS005G020082F03LogP3_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F03LogP3 := by
  have hBridge1 : q11EdgeS005G020082F03LogP3 = N3.frac (21992720057561374528010975459551759178810767818734489889) (113595628324857012622193816582524972445725205396971279769995235330244268321) := by simp only [q11EdgeS005G020082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F03LogP2 = N3.frac (7849692256886523490262432615707163841) (23455304679615694493558945855460973102475394137281) := by simp only [q11EdgeS005G020082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge10 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge9.trans hBridge8
  have hInt11 : (23455304679615694493558945855460973102475394137281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (113595628324857012622193816582524972445725205396971279769995235330244268321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7849692256886523490262432615707163841 : Int) * (2801730225572498529 : Int) * (113595628324857012622193816582524972445725205396971279769995235330244268321 : Int) = (21992720057561374528010975459551759178810767818734489889 : Int) * 23455304679615694493558945855460973102475394137281 * 4843067693065593987615841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogP2 * (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (21992720057561374528010975459551759178810767818734489889) (113595628324857012622193816582524972445725205396971279769995235330244268321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113595628324857012622193816582524972445725205396971279769995235330244268321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (113595628324857012622193816582524972445725205396971279769995235330244268321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21992720057561374528010975459551759178810767818734489889 : Int) * 113595628324857012622193816582524972445725205396971279769995235330244268321 = (21992720057561374528010975459551759178810767818734489889 : Int) * 113595628324857012622193816582524972445725205396971279769995235330244268321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F03LogP2 * (q11EdgeS005G020082F03LogY ^ 2)) = q11EdgeS005G020082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 2 q11EdgeS005G020082F03LogP2 q11EdgeS005G020082F03LogP3 q11EdgeS005G020082F03LogP2_exact hBridge19
theorem q11EdgeS005G020082F03LogP4_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F03LogP4 := by
  have hBridge1 : q11EdgeS005G020082F03LogP4 = N3.frac (61617668527824242689336141321263781389643788882437154117554229128017873281) (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961) := by simp only [q11EdgeS005G020082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F03LogP3 = N3.frac (21992720057561374528010975459551759178810767818734489889) (113595628324857012622193816582524972445725205396971279769995235330244268321) := by simp only [q11EdgeS005G020082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge10 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge9.trans hBridge8
  have hInt11 : (113595628324857012622193816582524972445725205396971279769995235330244268321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21992720057561374528010975459551759178810767818734489889 : Int) * (2801730225572498529 : Int) * (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 : Int) = (61617668527824242689336141321263781389643788882437154117554229128017873281 : Int) * 113595628324857012622193816582524972445725205396971279769995235330244268321 * 4843067693065593987615841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogP3 * (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (61617668527824242689336141321263781389643788882437154117554229128017873281) (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61617668527824242689336141321263781389643788882437154117554229128017873281 : Int) * 550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 = (61617668527824242689336141321263781389643788882437154117554229128017873281 : Int) * 550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F03LogP3 * (q11EdgeS005G020082F03LogY ^ 2)) = q11EdgeS005G020082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 3 q11EdgeS005G020082F03LogP3 q11EdgeS005G020082F03LogP4 q11EdgeS005G020082F03LogP3_exact hBridge19
theorem q11EdgeS005G020082F03LogP5_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F03LogP5 := by
  have hBridge1 : q11EdgeS005G020082F03LogP5 = N3.frac (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649) (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201) := by simp only [q11EdgeS005G020082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F03LogP4 = N3.frac (61617668527824242689336141321263781389643788882437154117554229128017873281) (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961) := by simp only [q11EdgeS005G020082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge10 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge9.trans hBridge8
  have hInt11 : (550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61617668527824242689336141321263781389643788882437154117554229128017873281 : Int) * (2801730225572498529 : Int) * (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 : Int) = (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649 : Int) * 550151317613601896912594435881201647044265927881639863987257515173320822065006072417085146274072961 * 4843067693065593987615841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogP4 * (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649) (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649 : Int) * 2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 = (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649 : Int) * 2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F03LogP4 * (q11EdgeS005G020082F03LogY ^ 2)) = q11EdgeS005G020082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 4 q11EdgeS005G020082F03LogP4 q11EdgeS005G020082F03LogP5 q11EdgeS005G020082F03LogP4_exact hBridge19
theorem q11EdgeS005G020082F03LogP6_exact : (q11EdgeS005G020082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F03LogP6 := by
  have hBridge1 : q11EdgeS005G020082F03LogP6 = N3.frac (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321) (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041) := by simp only [q11EdgeS005G020082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F03LogP5 = N3.frac (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649) (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201) := by simp only [q11EdgeS005G020082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge10 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge9.trans hBridge8
  have hInt11 : (2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (172636084343712458823037326834840116410117136561991791323316711491789159165116803364080903649 : Int) * (2801730225572498529 : Int) * (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 : Int) = (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321 : Int) * 2664420072631903823015287768667545948178486200592353224353000031476986281960940219323217883000524827249953746807456873375201 * 4843067693065593987615841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F03LogP5 * (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321) (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321 : Int) * 12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 = (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321 : Int) * 12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F03LogP5 * (q11EdgeS005G020082F03LogY ^ 2)) = q11EdgeS005G020082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03LogY ^ 2) 5 q11EdgeS005G020082F03LogP5 q11EdgeS005G020082F03LogP6 q11EdgeS005G020082F03LogP5_exact hBridge19
def q11EdgeS005G020082F03LogPositive : QI := ⟨((762541525833 : Rat) / 274877906944), ((1525083051667 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082F03LogPositive_exact : logPos q11EdgeS005G020082F03LogArgument q11EdgeS005G020082F03LogK = q11EdgeS005G020082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082F03LogArgument q11EdgeS005G020082F03LogK q11EdgeS005G020082F03LogDown q11EdgeS005G020082F03LogUp q11EdgeS005G020082F03LogY q11EdgeS005G020082F03LogH0 q11EdgeS005G020082F03LogP6 q11EdgeS005G020082F03LogPositive
    q11EdgeS005G020082F03LogDown_exact q11EdgeS005G020082F03LogUp_exact q11EdgeS005G020082F03LogY_exact q11EdgeS005G020082F03LogH0_exact q11EdgeS005G020082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F03LogDown = N3.frac (1101185464753) (1099511627776) := by simp only [q11EdgeS005G020082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F03LogUp = N3.frac (550592732377) (549755813888) := by simp only [q11EdgeS005G020082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F03LogY = N3.frac (1673836977) (2200697092529) := by simp only [q11EdgeS005G020082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082F03LogH0 = N3.frac (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012) (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385) := by simp only [q11EdgeS005G020082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F03LogP6 = N3.frac (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321) (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041) := by simp only [q11EdgeS005G020082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1101185464753 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2200697092529 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2200697092529 ≤ (1673836977 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1673836977 : Int) * (1025801925773217115634074126410095554433839712356292843262807939116834166186929535531463402691049595036625947819269033788848012 : Int) * (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) = (1717025194437020124397598073944190205114677210633006759693753257342921750540645750665998790346520119113180180777565021866836212718539724 : Int) * 2200697092529 * 1025801727963282971860885790937005190048717187228055991375905012118639718554961984439438884955202058491232192520870896249452385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0) = N3.frac (1717025194437020124397598073944190205114677210633006759693753257342921750540645750665998790346520119113180180777565021866836212718539724) (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1717025194437020124397598073944190205114677210633006759693753257342921750540645750665998790346520119113180180777565021866836212718539724 : Int) * (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) = (3434050388874040248795196147888380410229354421266013519387506514685843501081291501331997580693040238226360361555130043733672425437079448 : Int) * 1 * 2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) = N3.frac (3434050388874040248795196147888380410229354421266013519387506514685843501081291501331997580693040238226360361555130043733672425437079448) (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28397722162774906473947361094155520862905210196326655322191305055811770380127816022459323871685338490191978108627516804474210420194316216505773204825942968904689 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1673836977 : Int) * (483679735530262388932666917971537078113781869891165809351861595676824307290410202840703385137834659801043232321 : Int) * (28397722162774906473947361094155520862905210196326655322191305055811770380127816022459323871685338490191978108627516804474210420194316216505773204825942968904689 : Int) = (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * 2200697092529 * 12903966774519056823576145314633668808185074566725855825501916610030789504683695185471553810082867381122590797704233196891356213524177628872644159041 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) = N3.frac (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617) (28397722162774906473947361094155520862905210196326655322191305055811770380127816022459323871685338490191978108627516804474210420194316216505773204825942968904689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2200697092529 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1673836977 : Int) * (1673836977 : Int) * (4843067693065593987615841 : Int) = (2801730225572498529 : Int) * 2200697092529 * 2200697092529 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) = N3.frac (2801730225572498529) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082F03LogY ^ 2) = (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogY) := pow_two q11EdgeS005G020082F03LogY
  have hBridge38 : (q11EdgeS005G020082F03LogY ^ 2) = N3.frac (2801730225572498529) (4843067693065593987615841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4843067693065593987615841 - (2801730225572498529 : Int) * 1) * (4843067693065593987615841 : Int) = (4843064891335368415117312 : Int) * 1 * 4843067693065593987615841 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2)) = N3.frac (4843064891335368415117312) (4843067693065593987615841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28397722162774906473947361094155520862905210196326655322191305055811770380127816022459323871685338490191978108627516804474210420194316216505773204825942968904689 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4843067693065593987615841 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (28397705734601367876478475146832884831582304177192170661534625221646303828743128682353999481239161271641813265709200798596301364280767040546409223061336278171648 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4843064891335368415117312 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * 4843067693065593987615841 * (28397705734601367876478475146832884831582304177192170661534625221646303828743128682353999481239161271641813265709200798596301364280767040546409223061336278171648 : Int) = (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * 28397722162774906473947361094155520862905210196326655322191305055811770380127816022459323871685338490191978108627516804474210420194316216505773204825942968904689 * (4843064891335368415117312 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))) = N3.frac (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617) (28397705734601367876478475146832884831582304177192170661534625221646303828743128682353999481239161271641813265709200798596301364280767040546409223061336278171648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (28397705734601367876478475146832884831582304177192170661534625221646303828743128682353999481239161271641813265709200798596301364280767040546409223061336278171648 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * (14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 : Int) = (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * 1 * 28397705734601367876478475146832884831582304177192170661534625221646303828743128682353999481239161271641813265709200798596301364280767040546409223061336278171648 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2)))) = N3.frac (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617) (14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G020082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G020082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G020082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((550592732377 : Int) * 1099511627776 - (1101185464753 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082F03LogUp - q11EdgeS005G020082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1101185464753 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1101185464753 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1101185464753 : Int) = (1 : Int) * 1099511627776 * (1101185464753 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082F03LogUp - q11EdgeS005G020082F03LogDown) / q11EdgeS005G020082F03LogDown) = N3.frac (1) (1101185464753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3434050388874040248795196147888380410229354421266013519387506514685843501081291501331997580693040238226360361555130043733672425437079448 : Int) * 14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 - (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * 2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665) * (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 : Int) = (68724499476993526390952873328102896497556465498064383529264399758832052997411443341691894457685327223158305976104747339199746042832611999809250052451038253383 : Int) * 2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 * 14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) = N3.frac (68724499476993526390952873328102896497556465498064383529264399758832052997411443341691894457685327223158305976104747339199746042832611999809250052451038253383) (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((68724499476993526390952873328102896497556465498064383529264399758832052997411443341691894457685327223158305976104747339199746042832611999809250052451038253383 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440) * (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 : Int) = (11952324312348295881371541399780212885173055916923717102582253683291514617839273396073353106470426288875325766203918983625572829160968343283863759904373435964672129355400636567 : Int) * 45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogK : Rat) * L2.lo)) = N3.frac (11952324312348295881371541399780212885173055916923717102582253683291514617839273396073353106470426288875325766203918983625572829160968343283863759904373435964672129355400636567) (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (496959850355523937838373315069575484552690323100862986576855941378810317003004751941194990921685322253731732149911013975435273874913423209562161403573384868003840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3434050388874040248795196147888380410229354421266013519387506514685843501081291501331997580693040238226360361555130043733672425437079448 : Int) * 14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 + (809601026356133889107853450525384594873385507136036297331278342630091867475099275012839766732779895287201625434491333617 : Int) * 2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665) * (496959850355523937838373315069575484552690323100862986576855941378810317003004751941194990921685322253731732149911013975435273874913423209562161403573384868003840 : Int) = (755969494246928790300481606609131861529793192323637591059458138883929504612662862258133379847728083438847796460409169982095990142453324668005864357375814140403 : Int) * 2257478880240021033039945880773595860334794997798973753077772858475568939030363692441997294001098890535370482519326560527144274377924731665 * 14198852867300683938239237573416442415791152088596085330767312610823151914371564341176999740619580635820906632854600399298150682140383520273204611530668139085824 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) = N3.frac (755969494246928790300481606609131861529793192323637591059458138883929504612662862258133379847728083438847796460409169982095990142453324668005864357375814140403) (496959850355523937838373315069575484552690323100862986576855941378810317003004751941194990921685322253731732149911013975435273874913423209562161403573384868003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (496959850355523937838373315069575484552690323100862986576855941378810317003004751941194990921685322253731732149911013975435273874913423209562161403573384868003840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1101185464753 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((755969494246928790300481606609131861529793192323637591059458138883929504612662862258133379847728083438847796460409169982095990142453324668005864357375814140403 : Int) * 1101185464753 + (1 : Int) * 496959850355523937838373315069575484552690323100862986576855941378810317003004751941194990921685322253731732149911013975435273874913423209562161403573384868003840) * (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 : Int) = (68724499518020373965872663206090135725854296930537063656003830286453788444907620239681224326094127803395014241281707012224384226909174800464506536848911380153 : Int) * 496959850355523937838373315069575484552690323100862986576855941378810317003004751941194990921685322253731732149911013975435273874913423209562161403573384868003840 * 1101185464753 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogUp - q11EdgeS005G020082F03LogDown) / q11EdgeS005G020082F03LogDown)) = N3.frac (68724499518020373965872663206090135725854296930537063656003830286453788444907620239681224326094127803395014241281707012224384226909174800464506536848911380153) (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((68724499518020373965872663206090135725854296930537063656003830286453788444907620239681224326094127803395014241281707012224384226909174800464506536848911380153 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440) * (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 : Int) = (11952324312352208506470307007874861379744956452906330244939168680636895323206534083740099799965088797529030528702633151874340664159224734000320683968559101244691010768377452393 : Int) * 45178168214138539803488483188143225868426393009169362416077812852619119727545886540108635538335029295793793831810092179585024897719402109960196491233944078909440 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogUp - q11EdgeS005G020082F03LogDown) / q11EdgeS005G020082F03LogDown)) + ((q11EdgeS005G020082F03LogK : Rat) * L2.hi)) = N3.frac (11952324312352208506470307007874861379744956452906330244939168680636895323206534083740099799965088797529030528702633151874340664159224734000320683968559101244691010768377452393) (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3050166103332 : Int) * 4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 ≤ (11952324312348295881371541399780212885173055916923717102582253683291514617839273396073353106470426288875325766203918983625572829160968343283863759904373435964672129355400636567 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (11952324312348295881371541399780212885173055916923717102582253683291514617839273396073353106470426288875325766203918983625572829160968343283863759904373435964672129355400636567 : Int) * 1099511627776 < ((3050166103332 : Int)+1) * 4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogK : Rat) * L2.lo))) = N3.frac (3050166103332) 1099511627776 := root129_rdn_cert (3050166103332 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3050166103334 : Int)-1) * 4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 < (11952324312352208506470307007874861379744956452906330244939168680636895323206534083740099799965088797529030528702633151874340664159224734000320683968559101244691010768377452393 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (11952324312352208506470307007874861379744956452906330244939168680636895323206534083740099799965088797529030528702633151874340664159224734000320683968559101244691010768377452393 : Int) * 1099511627776 ≤ (3050166103334 : Int) * 4308525868810514431332443541349718653528823185841499559028416905652915928606594709406722596963408402995471366101273744543554773113193713184375428317446144000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogUp - q11EdgeS005G020082F03LogDown) / q11EdgeS005G020082F03LogDown)) + ((q11EdgeS005G020082F03LogK : Rat) * L2.hi))) = N3.frac (3050166103334) 1099511627776 := root129_rup_cert (3050166103334 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082F03LogPositive.lo = N3.frac (762541525833) (274877906944) := by simp only [q11EdgeS005G020082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082F03LogPositive.hi = N3.frac (1525083051667) (549755813888) := by simp only [q11EdgeS005G020082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3050166103332 : Int) * 274877906944 = (762541525833 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogK : Rat) * L2.lo))) = q11EdgeS005G020082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3050166103334 : Int) * 549755813888 = (1525083051667 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F03LogY * q11EdgeS005G020082F03LogP6) / ((1 : Rat) - (q11EdgeS005G020082F03LogY ^ 2))))) + ((q11EdgeS005G020082F03LogUp - q11EdgeS005G020082F03LogDown) / q11EdgeS005G020082F03LogDown)) + ((q11EdgeS005G020082F03LogK : Rat) * L2.hi))) = q11EdgeS005G020082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082F03LogValue : QI := ⟨((762541525833 : Rat) / 274877906944), ((1525083051667 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082F03LogValue_exact : logI q11EdgeS005G020082F03LogArgument = q11EdgeS005G020082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082F03LogArgument q11EdgeS005G020082F03LogK q11EdgeS005G020082F03LogPositive q11EdgeS005G020082F03LogValue q11EdgeS005G020082F03LogK_exact q11EdgeS005G020082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F03LogArgument = N3.frac (8905454130959638996406972605689054031962270201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (8905454130959638996406972605689054031962270201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F03LogPositive.lo = N3.frac (762541525833) (274877906944) := by simp only [q11EdgeS005G020082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082F03LogPositive.hi = N3.frac (1525083051667) (549755813888) := by simp only [q11EdgeS005G020082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082F03LogValue.lo = N3.frac (762541525833) (274877906944) := by simp only [q11EdgeS005G020082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082F03LogValue.hi = N3.frac (1525083051667) (549755813888) := by simp only [q11EdgeS005G020082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (762541525833 : Int) * 274877906944 = (762541525833 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F03LogPositive.lo = q11EdgeS005G020082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1525083051667 : Int) * 549755813888 = (1525083051667 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082F03LogPositive.hi = q11EdgeS005G020082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082F03AtanMagnitude : Rat := ((30583997704031906043367 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082F03AtanReduced : Rat := ((7356221032550000000000 : Rat) / 30583997704031906043367)
def q11EdgeS005G020082F03AtanRatio : Rat := ((-1159113573831906043367 : Rat) / 129692211848677624173468)
def q11EdgeS005G020082F03AtanDown : Rat := ((-9826795567 : Rat) / 1099511627776)
def q11EdgeS005G020082F03AtanUp : Rat := ((-4913397783 : Rat) / 549755813888)
def q11EdgeS005G020082F03AtanIndex : Nat := 1
theorem q11EdgeS005G020082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082F03AtanArgument = q11EdgeS005G020082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082F03AtanArgument = N3.frac (30583997704031906043367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 7356221032550000000000 ≤ (30583997704031906043367 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082F03AtanMagnitude = N3.frac (30583997704031906043367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30583997704031906043367 : Int) * 7356221032550000000000 = (30583997704031906043367 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F03AtanArgument = q11EdgeS005G020082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082F03AtanMagnitude = q11EdgeS005G020082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G020082F03AtanMagnitude = N3.frac (30583997704031906043367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 7356221032550000000000 < (30583997704031906043367 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 7356221032550000000000 * (30583997704031906043367 : Int) = (7356221032550000000000 : Int) * 1 * (30583997704031906043367 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G020082F03AtanMagnitude) = N3.frac (7356221032550000000000) (30583997704031906043367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G020082F03AtanReduced = N3.frac (7356221032550000000000) (30583997704031906043367) := by simp only [q11EdgeS005G020082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7356221032550000000000 : Int) * 30583997704031906043367 = (7356221032550000000000 : Int) * 30583997704031906043367 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G020082F03AtanMagnitude) = q11EdgeS005G020082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G020082F03AtanIndex_exact : atIdx q11EdgeS005G020082F03AtanReduced = q11EdgeS005G020082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G020082F03AtanReduced = N3.frac (7356221032550000000000) (30583997704031906043367) := by simp only [q11EdgeS005G020082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (30583997704031906043367 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 30583997704031906043367 ≤ (7356221032550000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (30583997704031906043367 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (7356221032550000000000 : Int) * 8 < (3 : Int) * 30583997704031906043367 := by decide +kernel
  have hBridge25 : q11EdgeS005G020082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G020082F03AtanIndex]
theorem q11EdgeS005G020082F03AtanRatio_exact : (q11EdgeS005G020082F03AtanReduced - (q11EdgeS005G020082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082F03AtanReduced * ((q11EdgeS005G020082F03AtanIndex : Rat) / 4)) = q11EdgeS005G020082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G020082F03AtanReduced = N3.frac (7356221032550000000000) (30583997704031906043367) := by simp only [q11EdgeS005G020082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G020082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G020082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122335990816127624173468 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7356221032550000000000 : Int) * 4 - (1 : Int) * 30583997704031906043367) * (122335990816127624173468 : Int) = (-1159113573831906043367 : Int) * 30583997704031906043367 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082F03AtanReduced - ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1159113573831906043367) (122335990816127624173468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7356221032550000000000 : Int) * (1 : Int) * (30583997704031906043367 : Int) = (1839055258137500000000 : Int) * 30583997704031906043367 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F03AtanReduced * ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1839055258137500000000) (30583997704031906043367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 30583997704031906043367 + (1839055258137500000000 : Int) * 1) * (30583997704031906043367 : Int) = (32423052962169406043367 : Int) * 1 * 30583997704031906043367 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082F03AtanReduced * ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (32423052962169406043367) (30583997704031906043367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (122335990816127624173468 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (30583997704031906043367 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129692211848677624173468 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32423052962169406043367 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1159113573831906043367 : Int) * 30583997704031906043367 * (129692211848677624173468 : Int) = (-1159113573831906043367 : Int) * 122335990816127624173468 * (32423052962169406043367 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082F03AtanReduced - ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F03AtanReduced * ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1159113573831906043367) (129692211848677624173468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082F03AtanRatio = N3.frac (-1159113573831906043367) (129692211848677624173468) := by simp only [q11EdgeS005G020082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (129692211848677624173468 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (129692211848677624173468 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1159113573831906043367 : Int) * 129692211848677624173468 = (-1159113573831906043367 : Int) * 129692211848677624173468 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082F03AtanReduced - ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F03AtanReduced * ((q11EdgeS005G020082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082F03AtanDown_exact : rdn q11EdgeS005G020082F03AtanRatio = q11EdgeS005G020082F03AtanDown := by
  have hBridge1 : q11EdgeS005G020082F03AtanRatio = N3.frac (-1159113573831906043367) (129692211848677624173468) := by simp only [q11EdgeS005G020082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (129692211848677624173468 : Nat) := by decide +kernel
  have hInt3 : (-9826795567 : Int) * 129692211848677624173468 ≤ (-1159113573831906043367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1159113573831906043367 : Int) * 1099511627776 < ((-9826795567 : Int)+1) * 129692211848677624173468 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082F03AtanRatio) = N3.frac (-9826795567) 1099511627776 := root129_rdn_cert (-9826795567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-9826795567 : Int) * 1099511627776 = (-9826795567 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082F03AtanRatio) = q11EdgeS005G020082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082F03AtanUp_exact : rup q11EdgeS005G020082F03AtanRatio = q11EdgeS005G020082F03AtanUp := by
  have hBridge1 : q11EdgeS005G020082F03AtanRatio = N3.frac (-1159113573831906043367) (129692211848677624173468) := by simp only [q11EdgeS005G020082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (129692211848677624173468 : Nat) := by decide +kernel
  have hInt3 : ((-9826795566 : Int)-1) * 129692211848677624173468 < (-1159113573831906043367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1159113573831906043367 : Int) * 1099511627776 ≤ (-9826795566 : Int) * 129692211848677624173468 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082F03AtanRatio) = N3.frac (-9826795566) 1099511627776 := root129_rup_cert (-9826795566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F03AtanUp = N3.frac (-4913397783) (549755813888) := by simp only [q11EdgeS005G020082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-9826795566 : Int) * 549755813888 = (-4913397783 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082F03AtanRatio) = q11EdgeS005G020082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082F03AtanH0 : Rat := ((8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G020082F03AtanH1 : Rat := ((2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G020082F03AtanH2 : Rat := ((1224355160268903072566638836173989506563365022560221824261166907816038859813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G020082F03AtanH3 : Rat := ((144679673624443170803761985847065568593815446936319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082F03AtanH4 : Rat := ((13297314922560880424104535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F03AtanP1 : Rat := ((96565911115610851489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082F03AtanP2 : Rat := ((9324975189588055404407851940011613517121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082F03AtanP3 : Rat := ((900474725313036606627191930587638816482886649494140889843169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082F03AtanP4 : Rat := ((86955162286432789833066970313440907128898472929714137934744181003259919760128641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082F03AtanP5 : Rat := ((8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082F03AtanP6 : Rat := ((810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082F03AtanH6_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 6 0 = q11EdgeS005G020082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082F03AtanH5_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 5 1 = q11EdgeS005G020082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-96565911115610851489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH6)) = q11EdgeS005G020082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F03AtanDown ^ 2) 5 0 q11EdgeS005G020082F03AtanH6 q11EdgeS005G020082F03AtanH5 q11EdgeS005G020082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ce367101c085454 : q11EdgeS005G020082F03AtanH4 = N3.frac (13297314922560880424104535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanH4_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 4 2 = q11EdgeS005G020082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH4 = N3.frac (13297314922560880424104535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ce367101c085454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-96565911115610851489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-96565911115610851489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH5) = N3.frac (-96565911115610851489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-96565911115610851489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297314922560880424104535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH5)) = N3.frac (13297314922560880424104535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297314922560880424104535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297314922560880424104535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH5)) = q11EdgeS005G020082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F03AtanDown ^ 2) 4 1 q11EdgeS005G020082F03AtanH5 q11EdgeS005G020082F03AtanH4 q11EdgeS005G020082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4467a73b99a5510 : q11EdgeS005G020082F03AtanH3 = N3.frac (144679673624443170803761985847065568593815446936319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanH3_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 3 3 = q11EdgeS005G020082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH3 = N3.frac (144679673624443170803761985847065568593815446936319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4467a73b99a5510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F03AtanH4 = N3.frac (13297314922560880424104535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ce367101c085454
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-96565911115610851489 : Int) * (13297314922560880424104535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1284067330888299771830370263778621731696402615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH4) = N3.frac (-1284067330888299771830370263778621731696402615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1284067330888299771830370263778621731696402615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144679673624443170803761985847065568593815446936319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH4)) = N3.frac (144679673624443170803761985847065568593815446936319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144679673624443170803761985847065568593815446936319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144679673624443170803761985847065568593815446936319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH4)) = q11EdgeS005G020082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F03AtanDown ^ 2) 3 2 q11EdgeS005G020082F03AtanH4 q11EdgeS005G020082F03AtanH3 q11EdgeS005G020082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e33651de5790ba1c : q11EdgeS005G020082F03AtanH2 = N3.frac (1224355160268903072566638836173989506563365022560221824261166907816038859813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanH2_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 2 4 = q11EdgeS005G020082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH2 = N3.frac (1224355160268903072566638836173989506563365022560221824261166907816038859813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e33651de5790ba1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F03AtanH3 = N3.frac (144679673624443170803761985847065568593815446936319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4467a73b99a5510
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-96565911115610851489 : Int) * (144679673624443170803761985847065568593815446936319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-13971124503453566917266368170604981016263594916422743421237935949328991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH3) = N3.frac (-13971124503453566917266368170604981016263594916422743421237935949328991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-13971124503453566917266368170604981016263594916422743421237935949328991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224355160268903072566638836173989506563365022560221824261166907816038859813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH3)) = N3.frac (1224355160268903072566638836173989506563365022560221824261166907816038859813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224355160268903072566638836173989506563365022560221824261166907816038859813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224355160268903072566638836173989506563365022560221824261166907816038859813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH3)) = q11EdgeS005G020082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F03AtanDown ^ 2) 2 3 q11EdgeS005G020082F03AtanH3 q11EdgeS005G020082F03AtanH2 q11EdgeS005G020082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4fdbcecf6a15fcb : q11EdgeS005G020082F03AtanH1 = N3.frac (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanH1_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 1 5 = q11EdgeS005G020082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH1 = N3.frac (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4fdbcecf6a15fcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F03AtanH2 = N3.frac (1224355160268903072566638836173989506563365022560221824261166907816038859813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e33651de5790ba1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-96565911115610851489 : Int) * (1224355160268903072566638836173989506563365022560221824261166907816038859813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-118230971580466372776735533850558523750542724437004957213168424259863237438605056597093633311557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH2) = N3.frac (-118230971580466372776735533850558523750542724437004957213168424259863237438605056597093633311557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-118230971580466372776735533850558523750542724437004957213168424259863237438605056597093633311557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH2)) = N3.frac (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH2)) = q11EdgeS005G020082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F03AtanDown ^ 2) 1 4 q11EdgeS005G020082F03AtanH2 q11EdgeS005G020082F03AtanH1 q11EdgeS005G020082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f6c3fd940507f65 : q11EdgeS005G020082F03AtanH0 = N3.frac (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanH0_exact : hsum (-q11EdgeS005G020082F03AtanDown ^ 2) 0 6 = q11EdgeS005G020082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge8 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (-96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F03AtanH0 = N3.frac (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f6c3fd940507f65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F03AtanH1 = N3.frac (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4fdbcecf6a15fcb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-96565911115610851489 : Int) * (2466946795517070678793473335091982133842373180597496944331619888610403920039201230219924116778433723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-238222964982842465756868642667674190996013375216656743466472956165636385925492752688463227172721583488337647267782363547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH1) = N3.frac (-238222964982842465756868642667674190996013375216656743466472956165636385925492752688463227172721583488337647267782363547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-238222964982842465756868642667674190996013375216656743466472956165636385925492752688463227172721583488337647267782363547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH1)) = N3.frac (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F03AtanDown ^ 2)) * q11EdgeS005G020082F03AtanH1)) = q11EdgeS005G020082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F03AtanDown ^ 2) 0 5 q11EdgeS005G020082F03AtanH1 q11EdgeS005G020082F03AtanH0 q11EdgeS005G020082F03AtanH1_exact hBridge33
theorem q11EdgeS005G020082F03AtanP0_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9de2d28a9e38caca : q11EdgeS005G020082F03AtanP1 = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanP1_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP1 = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9de2d28a9e38caca
  have hBridge2 : q11EdgeS005G020082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge10 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (96565911115610851489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F03AtanP0 * (q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96565911115610851489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (96565911115610851489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F03AtanP0 * (q11EdgeS005G020082F03AtanDown ^ 2)) = q11EdgeS005G020082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03AtanDown ^ 2) 0 q11EdgeS005G020082F03AtanP0 q11EdgeS005G020082F03AtanP1 q11EdgeS005G020082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d80271063cc51ea : q11EdgeS005G020082F03AtanP2 = N3.frac (9324975189588055404407851940011613517121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanP2_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP2 = N3.frac (9324975189588055404407851940011613517121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d80271063cc51ea
  have hBridge2 : q11EdgeS005G020082F03AtanP1 = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9de2d28a9e38caca
  have hBridge3 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge10 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96565911115610851489 : Int) * (96565911115610851489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9324975189588055404407851940011613517121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F03AtanP1 * (q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (9324975189588055404407851940011613517121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9324975189588055404407851940011613517121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9324975189588055404407851940011613517121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F03AtanP1 * (q11EdgeS005G020082F03AtanDown ^ 2)) = q11EdgeS005G020082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03AtanDown ^ 2) 1 q11EdgeS005G020082F03AtanP1 q11EdgeS005G020082F03AtanP2 q11EdgeS005G020082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c574ca65650cfe4 : q11EdgeS005G020082F03AtanP3 = N3.frac (900474725313036606627191930587638816482886649494140889843169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanP3_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP3 = N3.frac (900474725313036606627191930587638816482886649494140889843169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c574ca65650cfe4
  have hBridge2 : q11EdgeS005G020082F03AtanP2 = N3.frac (9324975189588055404407851940011613517121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d80271063cc51ea
  have hBridge3 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge10 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9324975189588055404407851940011613517121 : Int) * (96565911115610851489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (900474725313036606627191930587638816482886649494140889843169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F03AtanP2 * (q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (900474725313036606627191930587638816482886649494140889843169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (900474725313036606627191930587638816482886649494140889843169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (900474725313036606627191930587638816482886649494140889843169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F03AtanP2 * (q11EdgeS005G020082F03AtanDown ^ 2)) = q11EdgeS005G020082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03AtanDown ^ 2) 2 q11EdgeS005G020082F03AtanP2 q11EdgeS005G020082F03AtanP3 q11EdgeS005G020082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8903e6a9b2992592 : q11EdgeS005G020082F03AtanP4 = N3.frac (86955162286432789833066970313440907128898472929714137934744181003259919760128641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanP4_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP4 = N3.frac (86955162286432789833066970313440907128898472929714137934744181003259919760128641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8903e6a9b2992592
  have hBridge2 : q11EdgeS005G020082F03AtanP3 = N3.frac (900474725313036606627191930587638816482886649494140889843169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c574ca65650cfe4
  have hBridge3 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge10 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (900474725313036606627191930587638816482886649494140889843169 : Int) * (96565911115610851489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (86955162286432789833066970313440907128898472929714137934744181003259919760128641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F03AtanP3 * (q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (86955162286432789833066970313440907128898472929714137934744181003259919760128641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86955162286432789833066970313440907128898472929714137934744181003259919760128641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (86955162286432789833066970313440907128898472929714137934744181003259919760128641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F03AtanP3 * (q11EdgeS005G020082F03AtanDown ^ 2)) = q11EdgeS005G020082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03AtanDown ^ 2) 3 q11EdgeS005G020082F03AtanP3 q11EdgeS005G020082F03AtanP4 q11EdgeS005G020082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30a1b2e4addd1a7e : q11EdgeS005G020082F03AtanP5 = N3.frac (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanP5_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP5 = N3.frac (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30a1b2e4addd1a7e
  have hBridge2 : q11EdgeS005G020082F03AtanP4 = N3.frac (86955162286432789833066970313440907128898472929714137934744181003259919760128641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8903e6a9b2992592
  have hBridge3 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge10 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86955162286432789833066970313440907128898472929714137934744181003259919760128641 : Int) * (96565911115610851489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F03AtanP4 * (q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F03AtanP4 * (q11EdgeS005G020082F03AtanDown ^ 2)) = q11EdgeS005G020082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03AtanDown ^ 2) 4 q11EdgeS005G020082F03AtanP4 q11EdgeS005G020082F03AtanP5 q11EdgeS005G020082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3aeacbd6e4e4eb70 : q11EdgeS005G020082F03AtanP6 = N3.frac (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanP6_exact : (q11EdgeS005G020082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G020082F03AtanP6 = N3.frac (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aeacbd6e4e4eb70
  have hBridge2 : q11EdgeS005G020082F03AtanP5 = N3.frac (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30a1b2e4addd1a7e
  have hBridge3 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9826795567 : Int) * (-9826795567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (96565911115610851489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F03AtanDown ^ 2) = (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanDown) := pow_two q11EdgeS005G020082F03AtanDown
  have hBridge10 : (q11EdgeS005G020082F03AtanDown ^ 2) = N3.frac (96565911115610851489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8396904472395185643800324857298031347866863959623207433284298326526058804598541303611239818186396449 : Int) * (96565911115610851489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F03AtanP5 * (q11EdgeS005G020082F03AtanDown ^ 2)) = N3.frac (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F03AtanP5 * (q11EdgeS005G020082F03AtanDown ^ 2)) = q11EdgeS005G020082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F03AtanDown ^ 2) 5 q11EdgeS005G020082F03AtanP5 q11EdgeS005G020082F03AtanP6 q11EdgeS005G020082F03AtanP5_exact hBridge19
def q11EdgeS005G020082F03AtanSeries : QI := ⟨((-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183 : Rat) / (45045 * 2 ^ 520)), ((-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G020082F03AtanShifted : QI := ⟨((3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082F03AtanPositive : QI := ⟨((19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082F03AtanValue : QI := ⟨((1467578471445 : Rat) / 1099511627776), ((1467578471447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bf7910e141da0a95 : q11EdgeS005G020082F03AtanSeries.lo = N3.frac (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d83a260472db9ef3 : q11EdgeS005G020082F03AtanSeries.hi = N3.frac (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanSeries_exact : atser q11EdgeS005G020082F03AtanRatio = q11EdgeS005G020082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082F03AtanRatio q11EdgeS005G020082F03AtanDown q11EdgeS005G020082F03AtanUp q11EdgeS005G020082F03AtanH0 q11EdgeS005G020082F03AtanP6 q11EdgeS005G020082F03AtanSeries
    q11EdgeS005G020082F03AtanDown_exact q11EdgeS005G020082F03AtanUp_exact q11EdgeS005G020082F03AtanH0_exact q11EdgeS005G020082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F03AtanDown = N3.frac (-9826795567) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F03AtanUp = N3.frac (-4913397783) (549755813888) := by simp only [q11EdgeS005G020082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F03AtanH0 = N3.frac (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f6c3fd940507f65
  have hBridge7 : q11EdgeS005G020082F03AtanP6 = N3.frac (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aeacbd6e4e4eb70
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-9826795567 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-9826795567 : Int) * (8947257604606155420692003062347768470361434558778042815214768197457178373902429246639032685888504864341916153238302282184293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-87922871365750806868969195765429475816890116009960672073488684275704781116992660211403596046857263057173078026927841561174593529429131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanH0) = N3.frac (-87922871365750806868969195765429475816890116009960672073488684275704781116992660211403596046857263057173078026927841561174593529429131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082F03AtanDown) = N3.frac (9826795567) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9826795567) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9826795567 : Int) * (810854730927588729633099579524913606260359444944384748717235116864036223049204544001269791800475246916360880185415962561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) = N3.frac (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) / (13 : Rat)) = N3.frac (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-87922871365750806868969195765429475816890116009960672073488684275704781116992660211403596046857263057173078026927841561174593529429131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanH0) - (((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) / (13 : Rat))) = N3.frac (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-87922871365750806868969195765429475816890116009960672073488684275704781116992660211403596046857263057173078026927841561174593529429131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7968103675360206726357704484544984992057283641406060610236934982896238098387346435867934432435923104890925517178263718945472767087 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1381798981273254759921005306213682419690921495515730236390301045011638562010574229756082998699255881287882872536831793633790523998375131663625386951914082213273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanH0) + (((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) / (13 : Rat))) = N3.frac (-1381798981273254759921005306213682419690921495515730236390301045011638562010574229756082998699255881287882872536831793633790523998375131663625386951914082213273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4913397783 : Int) * 1099511627776 - (-9826795567 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082F03AtanUp - q11EdgeS005G020082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1381798981273254759921005306213682419690921495515730236390301045011638562010574229756082998699255881287882872536831793633790523998375131663625386951914082213273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanH0) + (((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F03AtanUp - q11EdgeS005G020082F03AtanDown)) = N3.frac (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082F03AtanSeries.lo = N3.frac (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf7910e141da0a95
  have hBridge53 : q11EdgeS005G020082F03AtanSeries.hi = N3.frac (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83a260472db9ef3
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanH0) - (((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) / (13 : Rat))) = q11EdgeS005G020082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082F03AtanDown * q11EdgeS005G020082F03AtanH0) + (((-q11EdgeS005G020082F03AtanDown) * q11EdgeS005G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F03AtanUp - q11EdgeS005G020082F03AtanDown)) = q11EdgeS005G020082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d51c79d77bd0ccfd : q11EdgeS005G020082F03AtanShifted.lo = N3.frac (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69b0a43ca3f7bbec : q11EdgeS005G020082F03AtanShifted.hi = N3.frac (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanShifted_exact : atanS q11EdgeS005G020082F03AtanReduced = q11EdgeS005G020082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082F03AtanReduced q11EdgeS005G020082F03AtanRatio q11EdgeS005G020082F03AtanIndex q11EdgeS005G020082F03AtanSeries q11EdgeS005G020082F03AtanShifted
    q11EdgeS005G020082F03AtanIndex_exact q11EdgeS005G020082F03AtanRatio_exact q11EdgeS005G020082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F03AtanSeries.lo = N3.frac (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf7910e141da0a95
  have hBridge9 : q11EdgeS005G020082F03AtanSeries.hi = N3.frac (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83a260472db9ef3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1381798981273254759921005361432640889937154109174622314287047039968614196954574258698042430170185903112193673101617410414737640892488965708992959244040358126183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G020082F03AtanSeries.lo) = N3.frac (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1381798981132635596472021436151098372474888319273284633053957419521187836764249359780946656340936692875387876695937389521426762670049677599151846140292241235353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G020082F03AtanSeries.hi) = N3.frac (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082F03AtanShifted.lo = N3.frac (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d51c79d77bd0ccfd
  have hBridge21 : q11EdgeS005G020082F03AtanShifted.hi = N3.frac (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69b0a43ca3f7bbec
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G020082F03AtanSeries.lo) = q11EdgeS005G020082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G020082F03AtanSeries.hi) = q11EdgeS005G020082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a6fc85a6d95dc4c : q11EdgeS005G020082F03AtanPositive.lo = N3.frac (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c07907ee19f4440 : q11EdgeS005G020082F03AtanPositive.hi = N3.frac (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F03AtanPositive_exact : atanP q11EdgeS005G020082F03AtanMagnitude = q11EdgeS005G020082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082F03AtanMagnitude q11EdgeS005G020082F03AtanReduced q11EdgeS005G020082F03AtanShifted q11EdgeS005G020082F03AtanPositive
    q11EdgeS005G020082F03AtanReduced_exact q11EdgeS005G020082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F03AtanMagnitude = N3.frac (30583997704031906043367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 7356221032550000000000 < (30583997704031906043367 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G020082F03AtanShifted.lo = N3.frac (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d51c79d77bd0ccfd
  have hBridge24 : q11EdgeS005G020082F03AtanShifted.hi = N3.frac (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69b0a43ca3f7bbec
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3480428826538248075824431298765658936463790450522120073257564511893496885592818789983397265971671602408428286675065674576453111606513360022665177050080583805548108940936441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F03AtanShifted.hi) = N3.frac (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3480428826524837587337358474680220605615704521472059892717003662365910754272199349386234202300044879395059060656229153301670626544003008521188577065606844838475870294965784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F03AtanShifted.lo) = N3.frac (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G020082F03AtanPositive.lo = N3.frac (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a6fc85a6d95dc4c
  have hBridge46 : q11EdgeS005G020082F03AtanPositive.hi = N3.frac (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c07907ee19f4440
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F03AtanShifted.hi) = q11EdgeS005G020082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F03AtanShifted.lo) = q11EdgeS005G020082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G020082F03AtanValue_exact : atanI q11EdgeS005G020082F03AtanArgument = q11EdgeS005G020082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082F03AtanArgument q11EdgeS005G020082F03AtanMagnitude q11EdgeS005G020082F03AtanPositive q11EdgeS005G020082F03AtanValue
    q11EdgeS005G020082F03AtanMagnitude_exact q11EdgeS005G020082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F03AtanArgument = N3.frac (30583997704031906043367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7356221032550000000000 ≤ (30583997704031906043367 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F03AtanPositive.lo = N3.frac (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a6fc85a6d95dc4c
  have hBridge10 : q11EdgeS005G020082F03AtanPositive.hi = N3.frac (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c07907ee19f4440
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1467578471445 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13199252386634717864469010875280973694085872403710104295721860133400417078935780243128287301551353475878673644156979649108811058032124090660249535798238838472957197164899991552 rfl
  have hInt13 : (19680944151922248854148537329099739520465642363409806484630217814779120268591882862625208681728215749078248539322787419833776103853218735384438594928534360337936810791209570377 : Int) * 1099511627776 < ((1467578471445 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1545735606633453189005402114078946687073991692690881048505625834188617606969076289343402829330681800007495424495614690752208074078816662348468816728105353527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G020082F03AtanPositive.lo) = N3.frac (1467578471445) 1099511627776 := root129_rdn_cert (1467578471445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1467578471447 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13199252500120723904707507960644730568164943937335820885111935925397573983968310864488894984368070792288605584105005008457733106489611991942164533478968051613317128443444330495 rfl
  have hInt17 : (19680944151935659342709335093151518706581100357406666267076577984788711326633639733060316918829366754753976215996034117487989434258992058585220290573562803070052641199811948471 : Int) * 1099511627776 ≤ (1467578471447 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1545735493147447148766905028715189812994920159065164459115550042191460701936545667982795146513964483597563484547589331403286025621328761066553819047376140386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G020082F03AtanPositive.hi) = N3.frac (1467578471447) 1099511627776 := root129_rup_cert (1467578471447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082F03AtanValue.lo = N3.frac (1467578471445) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082F03AtanValue.hi = N3.frac (1467578471447) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1467578471445 : Int) * 1099511627776 = (1467578471445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082F03AtanPositive.lo) = q11EdgeS005G020082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1467578471447 : Int) * 1099511627776 = (1467578471447 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082F03AtanPositive.hi) = q11EdgeS005G020082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082F03 : EV := ⟨⟨((1515096936887 : Rat) / 549755813888), ((757548468445 : Rat) / 274877906944)⟩, ⟨((762541525833 : Rat) / 549755813888), ((1525083051667 : Rat) / 1099511627776)⟩, ⟨((1467578471445 : Rat) / 1099511627776), ((1467578471447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082F03AtU_exact : edge q11EdgeS005G020082F03U q11EdgeS005G020082Y = q11EdgeS005G020082F03 := by
  refine q11Edge082_exact q11EdgeS005G020082F03U q11EdgeS005G020082Y q11EdgeS005G020082F03LogArgument q11EdgeS005G020082F03AtanArgument q11EdgeS005G020082F03LogValue q11EdgeS005G020082F03AtanValue q11EdgeS005G020082F03
    q11EdgeS005G020082F03LogArgument_exact q11EdgeS005G020082F03AtanArgument_exact q11EdgeS005G020082F03LogValue_exact q11EdgeS005G020082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F03U = N3.frac (91751993112095718130101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (23574241182188703245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (91751993112095718130101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082F03LogValue.lo = N3.frac (762541525833) (274877906944) := by simp only [q11EdgeS005G020082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082F03LogValue.hi = N3.frac (1525083051667) (549755813888) := by simp only [q11EdgeS005G020082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (762541525833 : Int) * (549755813888 : Int) = (762541525833 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) = N3.frac (762541525833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1525083051667 : Int) * (1099511627776 : Int) = (1525083051667 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) = N3.frac (1525083051667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082F03AtanValue.lo = N3.frac (1467578471445) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082F03AtanValue.hi = N3.frac (1467578471447) (1099511627776) := by simp only [q11EdgeS005G020082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((762541525833 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (212785711945 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) - (1 : Rat)) = N3.frac (212785711945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2592015229581231568330856333312000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (91751993112095718130101 : Int) * (212785711945 : Int) * (2592015229581231568330856333312000 : Int) = (3904702635346004714659917083951289 : Int) * 23574241182188703245000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) - (1 : Rat))) = N3.frac (3904702635346004714659917083951289) (2592015229581231568330856333312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (1467578471445 : Int) * (40500237962206743255169630208 : Int) = (50605460712006040268131640625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.lo) = N3.frac (50605460712006040268131640625) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2592015229581231568330856333312000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2592015229581231568330856333312000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3904702635346004714659917083951289 : Int) * 40500237962206743255169630208 + (50605460712006040268131640625 : Int) * 2592015229581231568330856333312000) * (2592015229581231568330856333312000 : Int) = (7143452120914391291820342083951289 : Int) * 2592015229581231568330856333312000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.lo)) = N3.frac (7143452120914391291820342083951289) (2592015229581231568330856333312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1525083051667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (425571423891 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) - (1 : Rat)) = N3.frac (425571423891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (91751993112095718130101 : Int) * (425571423891 : Int) * (25920152295812315683308563333120000 : Int) = (39047026353551799139711266557642991 : Int) * 23574241182188703245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) - (1 : Rat))) = N3.frac (39047026353551799139711266557642991) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (1467578471447 : Int) * (40500237962206743255169630208 : Int) = (50605460712075004840311796875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.hi) = N3.frac (50605460712075004840311796875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((39047026353551799139711266557642991 : Int) * 40500237962206743255169630208 + (50605460712075004840311796875 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (71434521209279802237510816557642991 : Int) * 25920152295812315683308563333120000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.hi)) = N3.frac (71434521209279802237510816557642991) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2592015229581231568330856333312000 : Nat) := by decide +kernel
  have hInt79 : (3030193873774 : Int) * 2592015229581231568330856333312000 ≤ (7143452120914391291820342083951289 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7143452120914391291820342083951289 : Int) * 1099511627776 < ((3030193873774 : Int)+1) * 2592015229581231568330856333312000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.lo))) = N3.frac (3030193873774) 1099511627776 := root129_rdn_cert (3030193873774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt83 : ((3030193873780 : Int)-1) * 25920152295812315683308563333120000 < (71434521209279802237510816557642991 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (71434521209279802237510816557642991 : Int) * 1099511627776 ≤ (3030193873780 : Int) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.hi))) = N3.frac (3030193873780) 1099511627776 := root129_rup_cert (3030193873780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082F03.g.lo = N3.frac (1515096936887) (549755813888) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3030193873774 : Int) * 549755813888 = (1515096936887 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.lo))) = q11EdgeS005G020082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082F03.g.hi = N3.frac (757548468445) (274877906944) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3030193873780 : Int) * 274877906944 = (757548468445 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F03AtanValue.hi))) = q11EdgeS005G020082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082F03.l.lo = N3.frac (762541525833) (549755813888) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (762541525833 : Int) * 549755813888 = (762541525833 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.lo) = q11EdgeS005G020082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082F03.l.hi = N3.frac (1525083051667) (1099511627776) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1525083051667 : Int) * 1099511627776 = (1525083051667 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F03LogValue.hi) = q11EdgeS005G020082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082F03.a.lo = N3.frac (1467578471445) (1099511627776) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1467578471445 : Int) * 1099511627776 = (1467578471445 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082F03AtanValue.lo = q11EdgeS005G020082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082F03.a.hi = N3.frac (1467578471447) (1099511627776) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1467578471447 : Int) * 1099511627776 = (1467578471447 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082F03AtanValue.hi = q11EdgeS005G020082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082F03_exact : edge (q11EdgeS005G020082X + frequencyEdge 3) q11EdgeS005G020082Y = q11EdgeS005G020082F03 := by
  rw [q11EdgeS005G020082F03U_exact]
  exact q11EdgeS005G020082F03AtU_exact

end Li2Lean.P0.Q11Data
end
