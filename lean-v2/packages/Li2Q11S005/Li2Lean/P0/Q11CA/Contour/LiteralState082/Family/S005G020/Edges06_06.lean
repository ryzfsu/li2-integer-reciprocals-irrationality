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

def q11EdgeS005G020082P06U : Rat := ((-14332092207753446472399 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082P06LogArgument : Rat := ((692434757969125952916012878575956497068815201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082P06AtanArgument : Rat := ((-4777364069251148824133 : Rat) / 7356221032550000000000)
theorem q11EdgeS005G020082P06U_exact : q11EdgeS005G020082X - pinnedEdge 6 = q11EdgeS005G020082P06U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (32 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (-14332092207753446472399 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 6) = N3.frac (-14332092207753446472399) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P06U = N3.frac (-14332092207753446472399) (23574241182188703245000) := by simp only [q11EdgeS005G020082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-14332092207753446472399 : Int) * 23574241182188703245000 = (-14332092207753446472399 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 6) = q11EdgeS005G020082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P06LogArgument_exact : q11EdgeS005G020082P06U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P06LogArgument := by
  have hBridge1 : q11EdgeS005G020082P06U = N3.frac (-14332092207753446472399) (23574241182188703245000) := by simp only [q11EdgeS005G020082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14332092207753446472399 : Int) * (-14332092207753446472399 : Int) * (555744847316001828742947680094673530025000000 : Int) = (205408867051547059480490378575956497068815201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06U * q11EdgeS005G020082P06U) = N3.frac (205408867051547059480490378575956497068815201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06U ^ 2) = (q11EdgeS005G020082P06U * q11EdgeS005G020082P06U) := pow_two q11EdgeS005G020082P06U
  have hBridge8 : (q11EdgeS005G020082P06U ^ 2) = N3.frac (205408867051547059480490378575956497068815201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((205408867051547059480490378575956497068815201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (692434757969125952916012878575956497068815201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P06U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P06LogArgument = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (692434757969125952916012878575956497068815201 : Int) * 555744847316001828742947680094673530025000000 = (692434757969125952916012878575956497068815201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P06U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P06AtanArgument_exact : q11EdgeS005G020082P06U / q11EdgeS005G020082Y = q11EdgeS005G020082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P06U = N3.frac (-14332092207753446472399) (23574241182188703245000) := by simp only [q11EdgeS005G020082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14332092207753446472399 : Int) * 4714848236437740649 * (7356221032550000000000 : Int) = (-4777364069251148824133 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06U / q11EdgeS005G020082Y) = N3.frac (-4777364069251148824133) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P06AtanArgument = N3.frac (-4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4777364069251148824133 : Int) * 7356221032550000000000 = (-4777364069251148824133 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P06U / q11EdgeS005G020082Y) = q11EdgeS005G020082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P06LogK : Int := 0
def q11EdgeS005G020082P06LogDown : Rat := ((684972673647 : Rat) / 549755813888)
def q11EdgeS005G020082P06LogUp : Rat := ((1369945347295 : Rat) / 1099511627776)
def q11EdgeS005G020082P06LogY : Rat := ((135216859759 : Rat) / 1234728487535)
theorem q11EdgeS005G020082P06LogK_exact : logRed q11EdgeS005G020082P06LogArgument = q11EdgeS005G020082P06LogK := by
  have hBridge1 : q11EdgeS005G020082P06LogArgument = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-146425297015626297835122794565931600400775199 : Int) * 692434757969125952916012878575956497068815201 + (182439775355976037682650693857200354212871155 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P06LogArgument.num = (692434757969125952916012878575956497068815201 : Int) ∧ q11EdgeS005G020082P06LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-146425297015626297835122794565931600400775199) (182439775355976037682650693857200354212871155) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 692434757969125952916012878575956497068815201 := by decide +kernel
  have hInt6 : (692434757969125952916012878575956497068815201 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 692434757969125952916012878575956497068815201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (692434757969125952916012878575956497068815201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (692434757969125952916012878575956497068815201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P06LogArgument / pow2z (0 : Int)) = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (692434757969125952916012878575956497068815201 : Int) * 3 ≤ (4 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 555744847316001828742947680094673530025000000 ≤ (692434757969125952916012878575956497068815201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 692434757969125952916012878575956497068815201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P06LogDown_exact : rdn (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK) = q11EdgeS005G020082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogArgument = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (692434757969125952916012878575956497068815201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (692434757969125952916012878575956497068815201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK) = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : (1369945347294 : Int) * 555744847316001828742947680094673530025000000 ≤ (692434757969125952916012878575956497068815201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (692434757969125952916012878575956497068815201 : Int) * 1099511627776 < ((1369945347294 : Int)+1) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK)) = N3.frac (1369945347294) 1099511627776 := root129_rdn_cert (1369945347294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P06LogDown = N3.frac (684972673647) (549755813888) := by simp only [q11EdgeS005G020082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369945347294 : Int) * 549755813888 = (684972673647 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK)) = q11EdgeS005G020082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P06LogUp_exact : rup (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK) = q11EdgeS005G020082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogArgument = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (692434757969125952916012878575956497068815201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (692434757969125952916012878575956497068815201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK) = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : ((1369945347295 : Int)-1) * 555744847316001828742947680094673530025000000 < (692434757969125952916012878575956497068815201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (692434757969125952916012878575956497068815201 : Int) * 1099511627776 ≤ (1369945347295 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK)) = N3.frac (1369945347295) 1099511627776 := root129_rup_cert (1369945347295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P06LogUp = N3.frac (1369945347295) (1099511627776) := by simp only [q11EdgeS005G020082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369945347295 : Int) * 1099511627776 = (1369945347295 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P06LogArgument / pow2z q11EdgeS005G020082P06LogK)) = q11EdgeS005G020082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P06LogY_exact : logCoordinate q11EdgeS005G020082P06LogDown = q11EdgeS005G020082P06LogY := by
  have hBridge1 : q11EdgeS005G020082P06LogDown = N3.frac (684972673647) (549755813888) := by simp only [q11EdgeS005G020082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((684972673647 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (135216859759 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P06LogDown - (1 : Rat)) = N3.frac (135216859759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((684972673647 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1234728487535 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P06LogDown + (1 : Rat)) = N3.frac (1234728487535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (135216859759 : Int) * 549755813888 * (1234728487535 : Int) = (135216859759 : Int) * 549755813888 * (1234728487535 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P06LogDown - (1 : Rat)) / (q11EdgeS005G020082P06LogDown + (1 : Rat))) = N3.frac (135216859759) (1234728487535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P06LogDown = ((q11EdgeS005G020082P06LogDown - (1 : Rat)) / (q11EdgeS005G020082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P06LogDown = N3.frac (135216859759) (1234728487535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135216859759 : Int) * 1234728487535 = (135216859759 : Int) * 1234728487535 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P06LogDown = q11EdgeS005G020082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P06LogH0 : Rat := ((5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588 : Rat) / 5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125)
def q11EdgeS005G020082P06LogH1 : Rat := ((1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623 : Rat) / 3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125)
def q11EdgeS005G020082P06LogH2 : Rat := ((495371724616038449957683310834751154107702166464500977996790641897729776608 : Rat) / 2455624988795362205640457578335964362989413533714341217017401022901808703125)
def q11EdgeS005G020082P06LogH3 : Rat := ((232269741809929265340395720878308832843433599418543 : Rat) / 1610716500309946621773759035849347319632993358683125)
def q11EdgeS005G020082P06LogH4 : Rat := ((16934651209702920815981204 : Rat) / 150930889355116396387246275)
def q11EdgeS005G020082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P06LogP1 : Rat := ((18283599163085073538081 : Rat) / 1524554437930468650376225)
def q11EdgeS005G020082P06LogP2 : Rat := ((334289998356365201508309677959287619357162561 : Rat) / 2324266234213487188706722995453603635834045250625)
def q11EdgeS005G020082P06LogP3 : Rat := ((6112024334176149406924924827860491087380690300007549844873340985441 : Rat) / 3543470402302109964849145134683931259724983454133248509404619080666390625)
def q11EdgeS005G020082P06LogP4 : Rat := ((111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721 : Rat) / 5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625)
def q11EdgeS005G020082P06LogP5 : Rat := ((2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401 : Rat) / 8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625)
def q11EdgeS005G020082P06LogP6 : Rat := ((37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481 : Rat) / 12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625)
theorem q11EdgeS005G020082P06LogH6_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 6 0 = q11EdgeS005G020082P06LogH6 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P06LogH5_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 5 1 = q11EdgeS005G020082P06LogH5 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18283599163085073538081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1524554437930468650376225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH6)) = q11EdgeS005G020082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 5 0 q11EdgeS005G020082P06LogH6 q11EdgeS005G020082P06LogH5 q11EdgeS005G020082P06LogH6_exact hBridge32
theorem q11EdgeS005G020082P06LogH4_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 4 2 = q11EdgeS005G020082P06LogH4 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH4 = N3.frac (16934651209702920815981204) (150930889355116396387246275) := by simp only [q11EdgeS005G020082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16770098817235155154138475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18283599163085073538081 : Int) * (1 : Int) * (16770098817235155154138475 : Int) = (18283599163085073538081 : Int) * 1524554437930468650376225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH5) = N3.frac (18283599163085073538081) (16770098817235155154138475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16770098817235155154138475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (150930889355116396387246275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16770098817235155154138475 + (18283599163085073538081 : Int) * 9) * (150930889355116396387246275 : Int) = (16934651209702920815981204 : Int) * 9 * 16770098817235155154138475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH5)) = N3.frac (16934651209702920815981204) (150930889355116396387246275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150930889355116396387246275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150930889355116396387246275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16934651209702920815981204 : Int) * 150930889355116396387246275 = (16934651209702920815981204 : Int) * 150930889355116396387246275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH5)) = q11EdgeS005G020082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 4 1 q11EdgeS005G020082P06LogH5 q11EdgeS005G020082P06LogH4 q11EdgeS005G020082P06LogH5_exact hBridge32
theorem q11EdgeS005G020082P06LogH3_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 3 3 = q11EdgeS005G020082P06LogH3 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH3 = N3.frac (232269741809929265340395720878308832843433599418543) (1610716500309946621773759035849347319632993358683125) := by simp only [q11EdgeS005G020082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P06LogH4 = N3.frac (16934651209702920815981204) (150930889355116396387246275) := by simp only [q11EdgeS005G020082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (150930889355116396387246275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (230102357187135231681965576549906759947570479811875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18283599163085073538081 : Int) * (16934651209702920815981204 : Int) * (230102357187135231681965576549906759947570479811875 : Int) = (309626374684861951204306332628867556551874229524 : Int) * 1524554437930468650376225 * 150930889355116396387246275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH4) = N3.frac (309626374684861951204306332628867556551874229524) (230102357187135231681965576549906759947570479811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (230102357187135231681965576549906759947570479811875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1610716500309946621773759035849347319632993358683125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 230102357187135231681965576549906759947570479811875 + (309626374684861951204306332628867556551874229524 : Int) * 7) * (1610716500309946621773759035849347319632993358683125 : Int) = (232269741809929265340395720878308832843433599418543 : Int) * 7 * 230102357187135231681965576549906759947570479811875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH4)) = N3.frac (232269741809929265340395720878308832843433599418543) (1610716500309946621773759035849347319632993358683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1610716500309946621773759035849347319632993358683125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1610716500309946621773759035849347319632993358683125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (232269741809929265340395720878308832843433599418543 : Int) * 1610716500309946621773759035849347319632993358683125 = (232269741809929265340395720878308832843433599418543 : Int) * 1610716500309946621773759035849347319632993358683125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH4)) = q11EdgeS005G020082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 3 2 q11EdgeS005G020082P06LogH4 q11EdgeS005G020082P06LogH3 q11EdgeS005G020082P06LogH4_exact hBridge32
theorem q11EdgeS005G020082P06LogH2_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 2 4 = q11EdgeS005G020082P06LogH2 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH2 = N3.frac (495371724616038449957683310834751154107702166464500977996790641897729776608) (2455624988795362205640457578335964362989413533714341217017401022901808703125) := by simp only [q11EdgeS005G020082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P06LogH3 = N3.frac (232269741809929265340395720878308832843433599418543) (1610716500309946621773759035849347319632993358683125) := by simp only [q11EdgeS005G020082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1610716500309946621773759035849347319632993358683125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18283599163085073538081 : Int) * (232269741809929265340395720878308832843433599418543 : Int) * (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) = (4246726856966008829591795167558281509819459721632734593310437317368035983 : Int) * 1524554437930468650376225 * 1610716500309946621773759035849347319632993358683125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH3) = N3.frac (4246726856966008829591795167558281509819459721632734593310437317368035983) (2455624988795362205640457578335964362989413533714341217017401022901808703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2455624988795362205640457578335964362989413533714341217017401022901808703125 + (4246726856966008829591795167558281509819459721632734593310437317368035983 : Int) * 5) * (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) = (495371724616038449957683310834751154107702166464500977996790641897729776608 : Int) * 5 * 2455624988795362205640457578335964362989413533714341217017401022901808703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH3)) = N3.frac (495371724616038449957683310834751154107702166464500977996790641897729776608) (2455624988795362205640457578335964362989413533714341217017401022901808703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (495371724616038449957683310834751154107702166464500977996790641897729776608 : Int) * 2455624988795362205640457578335964362989413533714341217017401022901808703125 = (495371724616038449957683310834751154107702166464500977996790641897729776608 : Int) * 2455624988795362205640457578335964362989413533714341217017401022901808703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH3)) = q11EdgeS005G020082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 2 3 q11EdgeS005G020082P06LogH3 q11EdgeS005G020082P06LogH2 q11EdgeS005G020082P06LogH3_exact hBridge32
theorem q11EdgeS005G020082P06LogH1_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 1 5 = q11EdgeS005G020082P06LogH1 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH1 = N3.frac (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623) (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125) := by simp only [q11EdgeS005G020082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P06LogH2 = N3.frac (495371724616038449957683310834751154107702166464500977996790641897729776608) (2455624988795362205640457578335964362989413533714341217017401022901808703125) := by simp only [q11EdgeS005G020082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2455624988795362205640457578335964362989413533714341217017401022901808703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18283599163085073538081 : Int) * (495371724616038449957683310834751154107702166464500977996790641897729776608 : Int) * (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) = (9057178049605810125300489159573160216539705704830777050348926721973836586959476727361708311009248 : Int) * 1524554437930468650376225 * 2455624988795362205640457578335964362989413533714341217017401022901808703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH2) = N3.frac (9057178049605810125300489159573160216539705704830777050348926721973836586959476727361708311009248) (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 + (9057178049605810125300489159573160216539705704830777050348926721973836586959476727361708311009248 : Int) * 3) * (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) = (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623 : Int) * 3 * 3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH2)) = N3.frac (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623) (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623 : Int) * 3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 = (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623 : Int) * 3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH2)) = q11EdgeS005G020082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 1 4 q11EdgeS005G020082P06LogH2 q11EdgeS005G020082P06LogH1 q11EdgeS005G020082P06LogH2_exact hBridge32
theorem q11EdgeS005G020082P06LogH0_exact : hsum (q11EdgeS005G020082P06LogY ^ 2) 0 6 = q11EdgeS005G020082P06LogH0 := by
  have hBridge1 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge8 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P06LogH0 = N3.frac (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588) (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125) := by simp only [q11EdgeS005G020082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P06LogH1 = N3.frac (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623) (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125) := by simp only [q11EdgeS005G020082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18283599163085073538081 : Int) * (1256968502903248078387240268131307707010874421218286030519836693466142921365249890734429211838743623 : Int) * (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) = (22981908267706124393780661590740740124014838256605482323661701314585237941079550753222806567947079149065549720642486407463 : Int) * 1524554437930468650376225 * 3743733974560926804785819336915203640383004146540365760408463300232507254334871242021202510583203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH1) = N3.frac (22981908267706124393780661590740740124014838256605482323661701314585237941079550753222806567947079149065549720642486407463) (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 + (22981908267706124393780661590740740124014838256605482323661701314585237941079550753222806567947079149065549720642486407463 : Int) * 1) * (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) = (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588 : Int) * 1 * 5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH1)) = N3.frac (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588) (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588 : Int) * 5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 = (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588 : Int) * 5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P06LogY ^ 2) * q11EdgeS005G020082P06LogH1)) = q11EdgeS005G020082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 0 5 q11EdgeS005G020082P06LogH1 q11EdgeS005G020082P06LogH0 q11EdgeS005G020082P06LogH1_exact hBridge32
theorem q11EdgeS005G020082P06LogP0_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P06LogP0 := by
  have hBridge1 : q11EdgeS005G020082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P06LogP1_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P06LogP1 := by
  have hBridge1 : q11EdgeS005G020082P06LogP1 = N3.frac (18283599163085073538081) (1524554437930468650376225) := by simp only [q11EdgeS005G020082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge10 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18283599163085073538081 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1 * 1524554437930468650376225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogP0 * (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18283599163085073538081 : Int) * 1524554437930468650376225 = (18283599163085073538081 : Int) * 1524554437930468650376225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P06LogP0 * (q11EdgeS005G020082P06LogY ^ 2)) = q11EdgeS005G020082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 0 q11EdgeS005G020082P06LogP0 q11EdgeS005G020082P06LogP1 q11EdgeS005G020082P06LogP0_exact hBridge19
theorem q11EdgeS005G020082P06LogP2_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P06LogP2 := by
  have hBridge1 : q11EdgeS005G020082P06LogP2 = N3.frac (334289998356365201508309677959287619357162561) (2324266234213487188706722995453603635834045250625) := by simp only [q11EdgeS005G020082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P06LogP1 = N3.frac (18283599163085073538081) (1524554437930468650376225) := by simp only [q11EdgeS005G020082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge10 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge9.trans hBridge8
  have hInt11 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2324266234213487188706722995453603635834045250625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18283599163085073538081 : Int) * (18283599163085073538081 : Int) * (2324266234213487188706722995453603635834045250625 : Int) = (334289998356365201508309677959287619357162561 : Int) * 1524554437930468650376225 * 1524554437930468650376225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogP1 * (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (334289998356365201508309677959287619357162561) (2324266234213487188706722995453603635834045250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2324266234213487188706722995453603635834045250625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2324266234213487188706722995453603635834045250625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (334289998356365201508309677959287619357162561 : Int) * 2324266234213487188706722995453603635834045250625 = (334289998356365201508309677959287619357162561 : Int) * 2324266234213487188706722995453603635834045250625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P06LogP1 * (q11EdgeS005G020082P06LogY ^ 2)) = q11EdgeS005G020082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 1 q11EdgeS005G020082P06LogP1 q11EdgeS005G020082P06LogP2 q11EdgeS005G020082P06LogP1_exact hBridge19
theorem q11EdgeS005G020082P06LogP3_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P06LogP3 := by
  have hBridge1 : q11EdgeS005G020082P06LogP3 = N3.frac (6112024334176149406924924827860491087380690300007549844873340985441) (3543470402302109964849145134683931259724983454133248509404619080666390625) := by simp only [q11EdgeS005G020082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P06LogP2 = N3.frac (334289998356365201508309677959287619357162561) (2324266234213487188706722995453603635834045250625) := by simp only [q11EdgeS005G020082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge10 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge9.trans hBridge8
  have hInt11 : (2324266234213487188706722995453603635834045250625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3543470402302109964849145134683931259724983454133248509404619080666390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (334289998356365201508309677959287619357162561 : Int) * (18283599163085073538081 : Int) * (3543470402302109964849145134683931259724983454133248509404619080666390625 : Int) = (6112024334176149406924924827860491087380690300007549844873340985441 : Int) * 2324266234213487188706722995453603635834045250625 * 1524554437930468650376225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogP2 * (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (6112024334176149406924924827860491087380690300007549844873340985441) (3543470402302109964849145134683931259724983454133248509404619080666390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3543470402302109964849145134683931259724983454133248509404619080666390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3543470402302109964849145134683931259724983454133248509404619080666390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6112024334176149406924924827860491087380690300007549844873340985441 : Int) * 3543470402302109964849145134683931259724983454133248509404619080666390625 = (6112024334176149406924924827860491087380690300007549844873340985441 : Int) * 3543470402302109964849145134683931259724983454133248509404619080666390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P06LogP2 * (q11EdgeS005G020082P06LogY ^ 2)) = q11EdgeS005G020082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 2 q11EdgeS005G020082P06LogP2 q11EdgeS005G020082P06LogP3 q11EdgeS005G020082P06LogP2_exact hBridge19
theorem q11EdgeS005G020082P06LogP4_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P06LogP4 := by
  have hBridge1 : q11EdgeS005G020082P06LogP4 = N3.frac (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721) (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625) := by simp only [q11EdgeS005G020082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P06LogP3 = N3.frac (6112024334176149406924924827860491087380690300007549844873340985441) (3543470402302109964849145134683931259724983454133248509404619080666390625) := by simp only [q11EdgeS005G020082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge10 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge9.trans hBridge8
  have hInt11 : (3543470402302109964849145134683931259724983454133248509404619080666390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6112024334176149406924924827860491087380690300007549844873340985441 : Int) * (18283599163085073538081 : Int) * (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 : Int) = (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721 : Int) * 3543470402302109964849145134683931259724983454133248509404619080666390625 * 1524554437930468650376225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogP3 * (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721) (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721 : Int) * 5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 = (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721 : Int) * 5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P06LogP3 * (q11EdgeS005G020082P06LogY ^ 2)) = q11EdgeS005G020082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 3 q11EdgeS005G020082P06LogP3 q11EdgeS005G020082P06LogP4 q11EdgeS005G020082P06LogP3_exact hBridge19
theorem q11EdgeS005G020082P06LogP5_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P06LogP5 := by
  have hBridge1 : q11EdgeS005G020082P06LogP5 = N3.frac (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401) (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625) := by simp only [q11EdgeS005G020082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P06LogP4 = N3.frac (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721) (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625) := by simp only [q11EdgeS005G020082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge10 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge9.trans hBridge8
  have hInt11 : (5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111749803001098649125961035302839967083453600889857899492188756688738000602829612980078721 : Int) * (18283599163085073538081 : Int) * (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 : Int) = (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401 : Int) * 5402213527504944884250821553990192843265518248975996768266180808416316384321603523840119062890625 * 1524554437930468650376225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogP4 * (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401) (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401 : Int) * 8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 = (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401 : Int) * 8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P06LogP4 * (q11EdgeS005G020082P06LogY ^ 2)) = q11EdgeS005G020082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 4 q11EdgeS005G020082P06LogP4 q11EdgeS005G020082P06LogP5 q11EdgeS005G020082P06LogP4_exact hBridge19
theorem q11EdgeS005G020082P06LogP6_exact : (q11EdgeS005G020082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P06LogP6 := by
  have hBridge1 : q11EdgeS005G020082P06LogP6 = N3.frac (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481) (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625) := by simp only [q11EdgeS005G020082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P06LogP5 = N3.frac (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401) (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625) := by simp only [q11EdgeS005G020082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge10 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge9.trans hBridge8
  have hInt11 : (8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2043188604625809100361010080644873377192538149686264922764620378331348150102388403072297864985925741965371274401 : Int) * (18283599163085073538081 : Int) * (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 : Int) = (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481 : Int) * 8235968608005675592706753140189799635495513602843715238690495947109332568517280305964321024292338075496978735842275390625 * 1524554437930468650376225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P06LogP5 * (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481) (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481 : Int) * 12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 = (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481 : Int) * 12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P06LogP5 * (q11EdgeS005G020082P06LogY ^ 2)) = q11EdgeS005G020082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06LogY ^ 2) 5 q11EdgeS005G020082P06LogP5 q11EdgeS005G020082P06LogP6 q11EdgeS005G020082P06LogP5_exact hBridge19
def q11EdgeS005G020082P06LogPositive : QI := ⟨((120893909365 : Rat) / 549755813888), ((241787818733 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P06LogPositive_exact : logPos q11EdgeS005G020082P06LogArgument q11EdgeS005G020082P06LogK = q11EdgeS005G020082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P06LogArgument q11EdgeS005G020082P06LogK q11EdgeS005G020082P06LogDown q11EdgeS005G020082P06LogUp q11EdgeS005G020082P06LogY q11EdgeS005G020082P06LogH0 q11EdgeS005G020082P06LogP6 q11EdgeS005G020082P06LogPositive
    q11EdgeS005G020082P06LogDown_exact q11EdgeS005G020082P06LogUp_exact q11EdgeS005G020082P06LogY_exact q11EdgeS005G020082P06LogH0_exact q11EdgeS005G020082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P06LogDown = N3.frac (684972673647) (549755813888) := by simp only [q11EdgeS005G020082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P06LogUp = N3.frac (1369945347295) (1099511627776) := by simp only [q11EdgeS005G020082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P06LogY = N3.frac (135216859759) (1234728487535) := by simp only [q11EdgeS005G020082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P06LogH0 = N3.frac (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588) (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125) := by simp only [q11EdgeS005G020082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P06LogP6 = N3.frac (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481) (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625) := by simp only [q11EdgeS005G020082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (684972673647 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1234728487535 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1234728487535 ≤ (135216859759 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135216859759 : Int) * (5730508153615639310139560587742271887522405765027300142736175392661352707923554802786497276402537365468471813659339332110588 : Int) * (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) = (774861317355251929388268470710630392251165362299989550206758110605516886886534197861132704642157354978307682563619267070590103075028292 : Int) * 1234728487535 * 5707526245347933185745779926151531147398390926770694660412513691346767469982475252033274469834590286319406263938696845703125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0) = N3.frac (774861317355251929388268470710630392251165362299989550206758110605516886886534197861132704642157354978307682563619267070590103075028292) (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (774861317355251929388268470710630392251165362299989550206758110605516886886534197861132704642157354978307682563619267070590103075028292 : Int) * (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) = (1549722634710503858776536941421260784502330724599979100413516221211033773773068395722265409284314709956615365127238534141180206150056584 : Int) * 1 * 7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) = N3.frac (1549722634710503858776536941421260784502330724599979100413516221211033773773068395722265409284314709956615365127238534141180206150056584) (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15503476217549589805889986578728941400037195686949170601743168606763712998101516853712612242083722605229019914508548496243299184349286233072304172249755859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135216859759 : Int) * (37356841461561402479120645931568168121421840319741374525601852532381250829429107544797376316601182812391271357760496119259056973964481 : Int) * (15503476217549589805889986578728941400037195686949170601743168606763712998101516853712612242083722605229019914508548496243299184349286233072304172249755859375 : Int) = (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * 1234728487535 * 12556182491991077041275682790370779796537429767587151875669037150254700588855250116761138134829891312854295603638648654824971373660326465087890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) = N3.frac (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079) (15503476217549589805889986578728941400037195686949170601743168606763712998101516853712612242083722605229019914508548496243299184349286233072304172249755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1234728487535 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (135216859759 : Int) * (135216859759 : Int) * (1524554437930468650376225 : Int) = (18283599163085073538081 : Int) * 1234728487535 * 1234728487535 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) = N3.frac (18283599163085073538081) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082P06LogY ^ 2) = (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogY) := pow_two q11EdgeS005G020082P06LogY
  have hBridge38 : (q11EdgeS005G020082P06LogY ^ 2) = N3.frac (18283599163085073538081) (1524554437930468650376225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1524554437930468650376225 - (18283599163085073538081 : Int) * 1) * (1524554437930468650376225 : Int) = (1506270838767383576838144 : Int) * 1 * 1524554437930468650376225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2)) = N3.frac (1506270838767383576838144) (1524554437930468650376225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15503476217549589805889986578728941400037195686949170601743168606763712998101516853712612242083722605229019914508548496243299184349286233072304172249755859375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1524554437930468650376225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15317546914047062507440389153981159385580237937712851466599265314810260604694910997473198617353914333537195979976148279314623601017893394034615910400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1506270838767383576838144 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * 1524554437930468650376225 * (15317546914047062507440389153981159385580237937712851466599265314810260604694910997473198617353914333537195979976148279314623601017893394034615910400000000000 : Int) = (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * 15503476217549589805889986578728941400037195686949170601743168606763712998101516853712612242083722605229019914508548496243299184349286233072304172249755859375 * (1506270838767383576838144 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))) = N3.frac (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079) (15317546914047062507440389153981159385580237937712851466599265314810260604694910997473198617353914333537195979976148279314623601017893394034615910400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15317546914047062507440389153981159385580237937712851466599265314810260604694910997473198617353914333537195979976148279314623601017893394034615910400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * (7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 : Int) = (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * 1 * 15317546914047062507440389153981159385580237937712851466599265314810260604694910997473198617353914333537195979976148279314623601017893394034615910400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2)))) = N3.frac (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079) (7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G020082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G020082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1369945347295 : Int) * 549755813888 - (684972673647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082P06LogUp - q11EdgeS005G020082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1369945347294 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (684972673647 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1369945347294 : Int) = (1 : Int) * 1099511627776 * (684972673647 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082P06LogUp - q11EdgeS005G020082P06LogDown) / q11EdgeS005G020082P06LogDown) = N3.frac (1) (1369945347294) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1549722634710503858776536941421260784502330724599979100413516221211033773773068395722265409284314709956615365127238534141180206150056584 : Int) * 7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 - (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * 7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875) * (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 : Int) = (389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767 : Int) * 7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 * 7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) = N3.frac (389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767) (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767 : Int) * 1 + (0 : Int) * 1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000) * (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 : Int) = (389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767 : Int) * 1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogK : Rat) * L2.lo)) = N3.frac (389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767) (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1549722634710503858776536941421260784502330724599979100413516221211033773773068395722265409284314709956615365127238534141180206150056584 : Int) * 7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 + (5051274792947144748186611306570346899822831466194161158378200848941594599723918064917395643473010119876631746618014520068115645839146141624220079 : Int) * 7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875) * (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) = (77810067094973043338525719999002816179137367192335243650620764895178714778267049735218753767542099294862500124504451568576770582497802074310113509599619285653 : Int) * 7047245248484770872274121069226044046851658379104246759812443469304074015422800180898612919632392645853563098192232168253894794873046875 * 7658773457023531253720194576990579692790118968856425733299632657405130302347455498736599308676957166768597989988074139657311800508946697017307955200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) = N3.frac (77810067094973043338525719999002816179137367192335243650620764895178714778267049735218753767542099294862500124504451568576770582497802074310113509599619285653) (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1369945347294 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((77810067094973043338525719999002816179137367192335243650620764895178714778267049735218753767542099294862500124504451568576770582497802074310113509599619285653 : Int) * 1369945347294 + (1 : Int) * 353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000) * (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) = (77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653 : Int) * 353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 * 1369945347294 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogUp - q11EdgeS005G020082P06LogDown) / q11EdgeS005G020082P06LogDown)) = N3.frac (77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653) (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653 : Int) * 1 + (0 : Int) * 353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000) * (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Int) = (77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653 : Int) * 353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogUp - q11EdgeS005G020082P06LogDown) / q11EdgeS005G020082P06LogDown)) + ((q11EdgeS005G020082P06LogK : Rat) * L2.hi)) = N3.frac (77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653) (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 : Nat) := by decide +kernel
  have hInt113 : (241787818730 : Int) * 1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 ≤ (389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (389050335472531527738287019121351866472051335693958070115722122020722845099124231971021318691718659687027969947139253975946330204217540943172882030567706751767 : Int) * 1099511627776 < ((241787818730 : Int)+1) * 1769176668572435719609364947284823909034517481805834344392215143860585099842262220208154440304377105523546135687245126260839025917566687010998137651200000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogK : Rat) * L2.lo))) = N3.frac (241787818730) 1099511627776 := root129_rdn_cert (241787818730 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 : Nat) := by decide +kernel
  have hInt117 : ((241787818733 : Int)-1) * 353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 < (77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (77810067095231327608342325732980166520594181368016808361034564230501239892246866505572284019400893333318685321357118990544199479640327066895537422559619285653 : Int) * 1099511627776 ≤ (241787818733 : Int) * 353835333714487143921872989456964781806903496361166868878443028772117019968452444041630888060875421104709227137449025252167805183513337402199627530240000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogUp - q11EdgeS005G020082P06LogDown) / q11EdgeS005G020082P06LogDown)) + ((q11EdgeS005G020082P06LogK : Rat) * L2.hi))) = N3.frac (241787818733) 1099511627776 := root129_rup_cert (241787818733 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082P06LogPositive.lo = N3.frac (120893909365) (549755813888) := by simp only [q11EdgeS005G020082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082P06LogPositive.hi = N3.frac (241787818733) (1099511627776) := by simp only [q11EdgeS005G020082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (241787818730 : Int) * 549755813888 = (120893909365 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogK : Rat) * L2.lo))) = q11EdgeS005G020082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (241787818733 : Int) * 1099511627776 = (241787818733 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P06LogY * q11EdgeS005G020082P06LogP6) / ((1 : Rat) - (q11EdgeS005G020082P06LogY ^ 2))))) + ((q11EdgeS005G020082P06LogUp - q11EdgeS005G020082P06LogDown) / q11EdgeS005G020082P06LogDown)) + ((q11EdgeS005G020082P06LogK : Rat) * L2.hi))) = q11EdgeS005G020082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082P06LogValue : QI := ⟨((120893909365 : Rat) / 549755813888), ((241787818733 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P06LogValue_exact : logI q11EdgeS005G020082P06LogArgument = q11EdgeS005G020082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P06LogArgument q11EdgeS005G020082P06LogK q11EdgeS005G020082P06LogPositive q11EdgeS005G020082P06LogValue q11EdgeS005G020082P06LogK_exact q11EdgeS005G020082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P06LogArgument = N3.frac (692434757969125952916012878575956497068815201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (692434757969125952916012878575956497068815201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P06LogPositive.lo = N3.frac (120893909365) (549755813888) := by simp only [q11EdgeS005G020082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P06LogPositive.hi = N3.frac (241787818733) (1099511627776) := by simp only [q11EdgeS005G020082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P06LogValue.lo = N3.frac (120893909365) (549755813888) := by simp only [q11EdgeS005G020082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P06LogValue.hi = N3.frac (241787818733) (1099511627776) := by simp only [q11EdgeS005G020082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (120893909365 : Int) * 549755813888 = (120893909365 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P06LogPositive.lo = q11EdgeS005G020082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (241787818733 : Int) * 1099511627776 = (241787818733 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P06LogPositive.hi = q11EdgeS005G020082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P06AtanMagnitude : Rat := ((4777364069251148824133 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082P06AtanReduced : Rat := ((4777364069251148824133 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082P06AtanRatio : Rat := ((-2959206820645404703468 : Rat) / 43756976337953446472399)
def q11EdgeS005G020082P06AtanDown : Rat := ((-74358024265 : Rat) / 1099511627776)
def q11EdgeS005G020082P06AtanUp : Rat := ((-9294753033 : Rat) / 137438953472)
def q11EdgeS005G020082P06AtanIndex : Nat := 3
theorem q11EdgeS005G020082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P06AtanArgument = q11EdgeS005G020082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P06AtanArgument = N3.frac (-4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4777364069251148824133 : Int) * 1 < (0 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P06AtanArgument) = N3.frac (4777364069251148824133) (7356221032550000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4777364069251148824133) (7356221032550000000000))
  have hBridge8 : q11EdgeS005G020082P06AtanMagnitude = N3.frac (4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4777364069251148824133 : Int) * 7356221032550000000000 = (4777364069251148824133 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P06AtanArgument) = q11EdgeS005G020082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P06AtanMagnitude = q11EdgeS005G020082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P06AtanMagnitude = N3.frac (4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4777364069251148824133 : Int) * 1 ≤ (1 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P06AtanReduced = N3.frac (4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4777364069251148824133 : Int) * 7356221032550000000000 = (4777364069251148824133 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P06AtanMagnitude = q11EdgeS005G020082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P06AtanIndex_exact : atIdx q11EdgeS005G020082P06AtanReduced = q11EdgeS005G020082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P06AtanReduced = N3.frac (4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 7356221032550000000000 ≤ (4777364069251148824133 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 7356221032550000000000 ≤ (4777364069251148824133 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 7356221032550000000000 ≤ (4777364069251148824133 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G020082P06AtanIndex]
theorem q11EdgeS005G020082P06AtanRatio_exact : (q11EdgeS005G020082P06AtanReduced - (q11EdgeS005G020082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P06AtanReduced * ((q11EdgeS005G020082P06AtanIndex : Rat) / 4)) = q11EdgeS005G020082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P06AtanReduced = N3.frac (4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G020082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G020082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4777364069251148824133 : Int) * 4 - (3 : Int) * 7356221032550000000000) * (7356221032550000000000 : Int) = (-739801705161351175867 : Int) * 7356221032550000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P06AtanReduced - ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-739801705161351175867) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4777364069251148824133 : Int) * (3 : Int) * (29424884130200000000000 : Int) = (14332092207753446472399 : Int) * 7356221032550000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P06AtanReduced * ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (14332092207753446472399) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 29424884130200000000000 + (14332092207753446472399 : Int) * 1) * (29424884130200000000000 : Int) = (43756976337953446472399 : Int) * 1 * 29424884130200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P06AtanReduced * ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (43756976337953446472399) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43756976337953446472399 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43756976337953446472399 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-739801705161351175867 : Int) * 29424884130200000000000 * (43756976337953446472399 : Int) = (-2959206820645404703468 : Int) * 7356221032550000000000 * (43756976337953446472399 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P06AtanReduced - ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P06AtanReduced * ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2959206820645404703468) (43756976337953446472399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P06AtanRatio = N3.frac (-2959206820645404703468) (43756976337953446472399) := by simp only [q11EdgeS005G020082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (43756976337953446472399 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (43756976337953446472399 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2959206820645404703468 : Int) * 43756976337953446472399 = (-2959206820645404703468 : Int) * 43756976337953446472399 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P06AtanReduced - ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P06AtanReduced * ((q11EdgeS005G020082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P06AtanDown_exact : rdn q11EdgeS005G020082P06AtanRatio = q11EdgeS005G020082P06AtanDown := by
  have hBridge1 : q11EdgeS005G020082P06AtanRatio = N3.frac (-2959206820645404703468) (43756976337953446472399) := by simp only [q11EdgeS005G020082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (43756976337953446472399 : Nat) := by decide +kernel
  have hInt3 : (-74358024265 : Int) * 43756976337953446472399 ≤ (-2959206820645404703468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2959206820645404703468 : Int) * 1099511627776 < ((-74358024265 : Int)+1) * 43756976337953446472399 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P06AtanRatio) = N3.frac (-74358024265) 1099511627776 := root129_rdn_cert (-74358024265 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-74358024265 : Int) * 1099511627776 = (-74358024265 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P06AtanRatio) = q11EdgeS005G020082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P06AtanUp_exact : rup q11EdgeS005G020082P06AtanRatio = q11EdgeS005G020082P06AtanUp := by
  have hBridge1 : q11EdgeS005G020082P06AtanRatio = N3.frac (-2959206820645404703468) (43756976337953446472399) := by simp only [q11EdgeS005G020082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (43756976337953446472399 : Nat) := by decide +kernel
  have hInt3 : ((-74358024264 : Int)-1) * 43756976337953446472399 < (-2959206820645404703468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2959206820645404703468 : Int) * 1099511627776 ≤ (-74358024264 : Int) * 43756976337953446472399 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P06AtanRatio) = N3.frac (-74358024264) 1099511627776 := root129_rup_cert (-74358024264 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P06AtanUp = N3.frac (-9294753033) (137438953472) := by simp only [q11EdgeS005G020082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-74358024264 : Int) * 137438953472 = (-9294753033 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P06AtanRatio) = q11EdgeS005G020082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P06AtanH0 : Rat := ((255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS005G020082P06AtanH1 : Rat := ((70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553 : Rat) / (99 * 2 ^ 320))
def q11EdgeS005G020082P06AtanH2 : Rat := ((174348455677410289019944608859161256602683153678196747817892453538963793699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G020082P06AtanH3 : Rat := ((144175897683477835752713994365107551486699294864799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082P06AtanH4 : Rat := ((13248421973807571962655911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P06AtanP1 : Rat := ((5529115772594328790225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P06AtanP2 : Rat := ((30571121226751381359926680568290312055550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P06AtanP3 : Rat := ((169031268560724348494474384684232726817998697492520635952492640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P06AtanP4 : Rat := ((934593453060728884359115154198008670714595276943446779916752832545108029175871937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P06AtanP5 : Rat := ((5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P06AtanP6 : Rat := ((28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P06AtanH6_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 6 0 = q11EdgeS005G020082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P06AtanH5_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 5 1 = q11EdgeS005G020082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5529115772594328790225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH6)) = q11EdgeS005G020082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P06AtanDown ^ 2) 5 0 q11EdgeS005G020082P06AtanH6 q11EdgeS005G020082P06AtanH5 q11EdgeS005G020082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4ec223b3c30be5a : q11EdgeS005G020082P06AtanH4 = N3.frac (13248421973807571962655911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanH4_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 4 2 = q11EdgeS005G020082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH4 = N3.frac (13248421973807571962655911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4ec223b3c30be5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5529115772594328790225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5529115772594328790225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH5) = N3.frac (-5529115772594328790225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5529115772594328790225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248421973807571962655911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH5)) = N3.frac (13248421973807571962655911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248421973807571962655911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248421973807571962655911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH5)) = q11EdgeS005G020082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P06AtanDown ^ 2) 4 1 q11EdgeS005G020082P06AtanH5 q11EdgeS005G020082P06AtanH4 q11EdgeS005G020082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_153ba7d1052fd9b7 : q11EdgeS005G020082P06AtanH3 = N3.frac (144175897683477835752713994365107551486699294864799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanH3_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 3 3 = q11EdgeS005G020082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH3 = N3.frac (144175897683477835752713994365107551486699294864799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_153ba7d1052fd9b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P06AtanH4 = N3.frac (13248421973807571962655911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4ec223b3c30be5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5529115772594328790225 : Int) * (13248421973807571962655911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-73252058897364735635829153400638208462575269975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH4) = N3.frac (-73252058897364735635829153400638208462575269975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-73252058897364735635829153400638208462575269975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144175897683477835752713994365107551486699294864799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH4)) = N3.frac (144175897683477835752713994365107551486699294864799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144175897683477835752713994365107551486699294864799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144175897683477835752713994365107551486699294864799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH4)) = q11EdgeS005G020082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P06AtanDown ^ 2) 3 2 q11EdgeS005G020082P06AtanH4 q11EdgeS005G020082P06AtanH3 q11EdgeS005G020082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9e760c261aa4e94 : q11EdgeS005G020082P06AtanH2 = N3.frac (174348455677410289019944608859161256602683153678196747817892453538963793699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanH2_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 2 4 = q11EdgeS005G020082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH2 = N3.frac (174348455677410289019944608859161256602683153678196747817892453538963793699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9e760c261aa4e94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P06AtanH3 = N3.frac (144175897683477835752713994365107551486699294864799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_153ba7d1052fd9b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5529115772594328790225 : Int) * (144175897683477835752713994365107551486699294864799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-113880747129951921760368742877535292847550422497905807229312077801112825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH3) = N3.frac (-113880747129951921760368742877535292847550422497905807229312077801112825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-113880747129951921760368742877535292847550422497905807229312077801112825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174348455677410289019944608859161256602683153678196747817892453538963793699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH3)) = N3.frac (174348455677410289019944608859161256602683153678196747817892453538963793699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174348455677410289019944608859161256602683153678196747817892453538963793699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174348455677410289019944608859161256602683153678196747817892453538963793699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH3)) = q11EdgeS005G020082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P06AtanDown ^ 2) 2 3 q11EdgeS005G020082P06AtanH3 q11EdgeS005G020082P06AtanH2 q11EdgeS005G020082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb08c97f9fec4e3a : q11EdgeS005G020082P06AtanH1 = N3.frac (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanH1_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 1 5 = q11EdgeS005G020082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH1 = N3.frac (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb08c97f9fec4e3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P06AtanH2 = N3.frac (174348455677410289019944608859161256602683153678196747817892453538963793699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9e760c261aa4e94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5529115772594328790225 : Int) * (174348455677410289019944608859161256602683153678196747817892453538963793699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-192798559242686495975121289868750142170602137913136184618713236150439871759812898407440629558455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH2) = N3.frac (-192798559242686495975121289868750142170602137913136184618713236150439871759812898407440629558455) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-192798559242686495975121289868750142170602137913136184618713236150439871759812898407440629558455 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH2)) = N3.frac (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH2)) = q11EdgeS005G020082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P06AtanDown ^ 2) 1 4 q11EdgeS005G020082P06AtanH2 q11EdgeS005G020082P06AtanH1 q11EdgeS005G020082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c551a1a7f39d31c : q11EdgeS005G020082P06AtanH0 = N3.frac (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanH0_exact : hsum (-q11EdgeS005G020082P06AtanDown ^ 2) 0 6 = q11EdgeS005G020082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge8 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (-5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P06AtanH0 = N3.frac (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c551a1a7f39d31c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P06AtanH1 = N3.frac (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb08c97f9fec4e3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5529115772594328790225 : Int) * (70294773626147346223060595013726469639718647099856405223633659821982811079001325252350308239348553 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-388667941587279131366237354710445406210224249292352284197447417759587436670390798430999553893644736931475791246594294425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH1) = N3.frac (-388667941587279131366237354710445406210224249292352284197447417759587436670390798430999553893644736931475791246594294425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-388667941587279131366237354710445406210224249292352284197447417759587436670390798430999553893644736931475791246594294425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH1)) = N3.frac (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P06AtanDown ^ 2)) * q11EdgeS005G020082P06AtanH1)) = q11EdgeS005G020082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P06AtanDown ^ 2) 0 5 q11EdgeS005G020082P06AtanH1 q11EdgeS005G020082P06AtanH0 q11EdgeS005G020082P06AtanH1_exact hBridge33
theorem q11EdgeS005G020082P06AtanP0_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91fdd5af0bf7ab0a : q11EdgeS005G020082P06AtanP1 = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanP1_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP1 = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91fdd5af0bf7ab0a
  have hBridge2 : q11EdgeS005G020082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge10 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5529115772594328790225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P06AtanP0 * (q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5529115772594328790225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5529115772594328790225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P06AtanP0 * (q11EdgeS005G020082P06AtanDown ^ 2)) = q11EdgeS005G020082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06AtanDown ^ 2) 0 q11EdgeS005G020082P06AtanP0 q11EdgeS005G020082P06AtanP1 q11EdgeS005G020082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6aef04a6d1f06e91 : q11EdgeS005G020082P06AtanP2 = N3.frac (30571121226751381359926680568290312055550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanP2_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP2 = N3.frac (30571121226751381359926680568290312055550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aef04a6d1f06e91
  have hBridge2 : q11EdgeS005G020082P06AtanP1 = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91fdd5af0bf7ab0a
  have hBridge3 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge10 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5529115772594328790225 : Int) * (5529115772594328790225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30571121226751381359926680568290312055550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P06AtanP1 * (q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (30571121226751381359926680568290312055550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30571121226751381359926680568290312055550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30571121226751381359926680568290312055550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P06AtanP1 * (q11EdgeS005G020082P06AtanDown ^ 2)) = q11EdgeS005G020082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06AtanDown ^ 2) 1 q11EdgeS005G020082P06AtanP1 q11EdgeS005G020082P06AtanP2 q11EdgeS005G020082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0077ed4587dbf8f8 : q11EdgeS005G020082P06AtanP3 = N3.frac (169031268560724348494474384684232726817998697492520635952492640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanP3_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP3 = N3.frac (169031268560724348494474384684232726817998697492520635952492640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0077ed4587dbf8f8
  have hBridge2 : q11EdgeS005G020082P06AtanP2 = N3.frac (30571121226751381359926680568290312055550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aef04a6d1f06e91
  have hBridge3 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge10 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30571121226751381359926680568290312055550625 : Int) * (5529115772594328790225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (169031268560724348494474384684232726817998697492520635952492640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P06AtanP2 * (q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (169031268560724348494474384684232726817998697492520635952492640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169031268560724348494474384684232726817998697492520635952492640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (169031268560724348494474384684232726817998697492520635952492640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P06AtanP2 * (q11EdgeS005G020082P06AtanDown ^ 2)) = q11EdgeS005G020082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06AtanDown ^ 2) 2 q11EdgeS005G020082P06AtanP2 q11EdgeS005G020082P06AtanP3 q11EdgeS005G020082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec873f7c4c0e9700 : q11EdgeS005G020082P06AtanP4 = N3.frac (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanP4_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP4 = N3.frac (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec873f7c4c0e9700
  have hBridge2 : q11EdgeS005G020082P06AtanP3 = N3.frac (169031268560724348494474384684232726817998697492520635952492640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0077ed4587dbf8f8
  have hBridge3 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge10 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169031268560724348494474384684232726817998697492520635952492640625 : Int) * (5529115772594328790225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P06AtanP3 * (q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P06AtanP3 * (q11EdgeS005G020082P06AtanDown ^ 2)) = q11EdgeS005G020082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06AtanDown ^ 2) 3 q11EdgeS005G020082P06AtanP3 q11EdgeS005G020082P06AtanP4 q11EdgeS005G020082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1d465abe9e84d6c : q11EdgeS005G020082P06AtanP5 = N3.frac (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanP5_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP5 = N3.frac (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d465abe9e84d6c
  have hBridge2 : q11EdgeS005G020082P06AtanP4 = N3.frac (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec873f7c4c0e9700
  have hBridge3 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge10 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (934593453060728884359115154198008670714595276943446779916752832545108029175871937890625 : Int) * (5529115772594328790225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P06AtanP4 * (q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P06AtanP4 * (q11EdgeS005G020082P06AtanDown ^ 2)) = q11EdgeS005G020082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06AtanDown ^ 2) 4 q11EdgeS005G020082P06AtanP4 q11EdgeS005G020082P06AtanP5 q11EdgeS005G020082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6043cb420d8337d7 : q11EdgeS005G020082P06AtanP6 = N3.frac (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanP6_exact : (q11EdgeS005G020082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P06AtanP6 = N3.frac (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6043cb420d8337d7
  have hBridge2 : q11EdgeS005G020082P06AtanP5 = N3.frac (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d465abe9e84d6c
  have hBridge3 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74358024265 : Int) * (-74358024265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5529115772594328790225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P06AtanDown ^ 2) = (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanDown) := pow_two q11EdgeS005G020082P06AtanDown
  have hBridge10 : (q11EdgeS005G020082P06AtanDown ^ 2) = N3.frac (5529115772594328790225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5167475402281473544635736032338288586286790079714585340076628493900427242737025756365289071043561494619140625 : Int) * (5529115772594328790225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P06AtanP5 * (q11EdgeS005G020082P06AtanDown ^ 2)) = N3.frac (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P06AtanP5 * (q11EdgeS005G020082P06AtanDown ^ 2)) = q11EdgeS005G020082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P06AtanDown ^ 2) 5 q11EdgeS005G020082P06AtanP5 q11EdgeS005G020082P06AtanP6 q11EdgeS005G020082P06AtanP5_exact hBridge19
def q11EdgeS005G020082P06AtanSeries : QI := ⟨((-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555 : Rat) / (1287 * 2 ^ 520)), ((-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS005G020082P06AtanShifted : QI := ⟨((1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G020082P06AtanPositive : QI := ⟨((1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G020082P06AtanValue : QI := ⟨((-633291978001 : Rat) / 1099511627776), ((-633291977999 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_77e47bd9560b59ee : q11EdgeS005G020082P06AtanSeries.lo = N3.frac (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1368e8dfaf56d7f : q11EdgeS005G020082P06AtanSeries.hi = N3.frac (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanSeries_exact : atser q11EdgeS005G020082P06AtanRatio = q11EdgeS005G020082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P06AtanRatio q11EdgeS005G020082P06AtanDown q11EdgeS005G020082P06AtanUp q11EdgeS005G020082P06AtanH0 q11EdgeS005G020082P06AtanP6 q11EdgeS005G020082P06AtanSeries
    q11EdgeS005G020082P06AtanDown_exact q11EdgeS005G020082P06AtanUp_exact q11EdgeS005G020082P06AtanH0_exact q11EdgeS005G020082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P06AtanDown = N3.frac (-74358024265) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P06AtanUp = N3.frac (-9294753033) (137438953472) := by simp only [q11EdgeS005G020082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P06AtanH0 = N3.frac (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c551a1a7f39d31c
  have hBridge7 : q11EdgeS005G020082P06AtanP6 = N3.frac (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6043cb420d8337d7
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-74358024265 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-74358024265 : Int) * (255254069989016671244569760673587730152430649240800775486037828879764527142996887469903890420840000575222938234055407549799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-18980188329983309923893246013651879183280710364977167891621618048549448476785213683306587941130721824455041198992488243942418237872735 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanH0) = N3.frac (-18980188329983309923893246013651879183280710364977167891621618048549448476785213683306587941130721824455041198992488243942418237872735) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082P06AtanDown) = N3.frac (74358024265) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-74358024265) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (74358024265 : Int) * (28571569751247719563401587467944032996327930478437804535232971112664720886932366272676078131641432205726317544145824194785400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) = N3.frac (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) / (13 : Rat)) = N3.frac (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-18980188329983309923893246013651879183280710364977167891621618048549448476785213683306587941130721824455041198992488243942418237872735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanH0) - (((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) / (13 : Rat))) = N3.frac (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-18980188329983309923893246013651879183280710364977167891621618048549448476785213683306587941130721824455041198992488243942418237872735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2124525476852417945321330446880902315202912910412911328924180313423567364519969212717515424197629480232749991896690404174276888713834228515625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-298293316532445994708263553907213427976006142891889557564041774994802976161339194388618039494443212955446548216659569320706395188584674698359527362757161600805 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanH0) + (((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) / (13 : Rat))) = N3.frac (-298293316532445994708263553907213427976006142891889557564041774994802976161339194388618039494443212955446548216659569320706395188584674698359527362757161600805) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-9294753033 : Int) * 1099511627776 - (-74358024265 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082P06AtanUp - q11EdgeS005G020082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-298293316532445994708263553907213427976006142891889557564041774994802976161339194388618039494443212955446548216659569320706395188584674698359527362757161600805 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanH0) + (((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P06AtanUp - q11EdgeS005G020082P06AtanDown)) = N3.frac (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082P06AtanSeries.lo = N3.frac (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e47bd9560b59ee
  have hBridge53 : q11EdgeS005G020082P06AtanSeries.hi = N3.frac (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1368e8dfaf56d7f
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanH0) - (((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) / (13 : Rat))) = q11EdgeS005G020082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082P06AtanDown * q11EdgeS005G020082P06AtanH0) + (((-q11EdgeS005G020082P06AtanDown) * q11EdgeS005G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P06AtanUp - q11EdgeS005G020082P06AtanDown)) = q11EdgeS005G020082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_10731c4b220d6b3b : q11EdgeS005G020082P06AtanShifted.lo = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14a6d1d92647b7ad : q11EdgeS005G020082P06AtanShifted.hi = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanShifted_exact : atanS q11EdgeS005G020082P06AtanReduced = q11EdgeS005G020082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P06AtanReduced q11EdgeS005G020082P06AtanRatio q11EdgeS005G020082P06AtanIndex q11EdgeS005G020082P06AtanSeries q11EdgeS005G020082P06AtanShifted
    q11EdgeS005G020082P06AtanIndex_exact q11EdgeS005G020082P06AtanRatio_exact q11EdgeS005G020082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P06AtanSeries.lo = N3.frac (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e47bd9560b59ee
  have hBridge9 : q11EdgeS005G020082P06AtanSeries.hi = N3.frac (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1368e8dfaf56d7f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-298293316532446415364307970685966601599434625310547967740798036751246103149041252254956214448347331023500539347296655405204790733284701205183492701934407694555 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G020082P06AtanSeries.lo) = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-298293316528428304324006871905425312341262337856391111754431957123647241154301340960757001141348379000803834049776872060353144864918233153660283339567966144293 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G020082P06AtanSeries.hi) = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P06AtanShifted.lo = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10731c4b220d6b3b
  have hBridge21 : q11EdgeS005G020082P06AtanShifted.hi = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14a6d1d92647b7ad
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G020082P06AtanSeries.lo) = q11EdgeS005G020082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G020082P06AtanSeries.hi) = q11EdgeS005G020082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_34322ccd30090e06 : q11EdgeS005G020082P06AtanPositive.lo = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eadad01a00a41859 : q11EdgeS005G020082P06AtanPositive.hi = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P06AtanPositive_exact : atanP q11EdgeS005G020082P06AtanMagnitude = q11EdgeS005G020082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P06AtanMagnitude q11EdgeS005G020082P06AtanReduced q11EdgeS005G020082P06AtanShifted q11EdgeS005G020082P06AtanPositive
    q11EdgeS005G020082P06AtanReduced_exact q11EdgeS005G020082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P06AtanMagnitude = N3.frac (4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4777364069251148824133 : Int) * 1 ≤ (1 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P06AtanShifted.lo = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10731c4b220d6b3b
  have hBridge10 : q11EdgeS005G020082P06AtanShifted.hi = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14a6d1d92647b7ad
  have hBridge11 : q11EdgeS005G020082P06AtanPositive.lo = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34322ccd30090e06
  have hBridge12 : q11EdgeS005G020082P06AtanPositive.hi = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eadad01a00a41859
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P06AtanShifted.lo = q11EdgeS005G020082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P06AtanShifted.hi = q11EdgeS005G020082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P06AtanValue_exact : atanI q11EdgeS005G020082P06AtanArgument = q11EdgeS005G020082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P06AtanArgument q11EdgeS005G020082P06AtanMagnitude q11EdgeS005G020082P06AtanPositive q11EdgeS005G020082P06AtanValue
    q11EdgeS005G020082P06AtanMagnitude_exact q11EdgeS005G020082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P06AtanArgument = N3.frac (-4777364069251148824133) (7356221032550000000000) := by simp only [q11EdgeS005G020082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4777364069251148824133 : Int) * 1 < (0 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P06AtanPositive.lo = N3.frac (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34322ccd30090e06
  have hBridge10 : q11EdgeS005G020082P06AtanPositive.hi = N3.frac (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eadad01a00a41859
  have hBridge11 : (-q11EdgeS005G020082P06AtanPositive.hi) = N3.frac (-1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-633291978001 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 202909143014720517349913044496296350418870576896265117841098300564192250833440150291155998938307092549068505171243096004973138246334685212291697704931408477493557925754437632 rfl
  have hInt14 : (-1213250680180132330196923106197399511566557406142911981318965393114018488009467416718545096366895528349887379844983499405529715911040276956046947903922888785159375445366555543 : Int) * 1099511627776 < ((-633291978001 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1903517713166446776003574525412263704032538579732447074191399694805669847152967925776228305473412232577527076064841809689458166340942565217525209798832047522506442074245562367 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P06AtanPositive.hi)) = N3.frac (-633291978001) 1099511627776 := root129_rdn_cert (-633291978001 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P06AtanPositive.lo) = N3.frac (-1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-633291977999 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 203129690246976522879694435047233764489194592593572158104979145412797734240723207053320208242440139654808107501517184138797192265485440324220163184832992092602944278377791487 rfl
  have hInt19 : (-1213250680178216345545014901129366609511883667368437964880634284427933226175472909629795635028129743279354784960928633877909621590386892755154453052980153489598828862569823337 : Int) * 1099511627776 ≤ (-633291977999 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1903297165934190770473793134861326289962214564035140033927518849957064363745684869014064096169279185471787473734567721555634112321791810105596744318930463907397055721622208512 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P06AtanPositive.lo)) = N3.frac (-633291977999) 1099511627776 := root129_rup_cert (-633291977999 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P06AtanValue.lo = N3.frac (-633291978001) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P06AtanValue.hi = N3.frac (-633291977999) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-633291978001 : Int) * 1099511627776 = (-633291978001 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P06AtanPositive.hi)) = q11EdgeS005G020082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-633291977999 : Int) * 1099511627776 = (-633291977999 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P06AtanPositive.lo)) = q11EdgeS005G020082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P06 : EV := ⟨⟨((527398433 : Rat) / 274877906944), ((2109593735 : Rat) / 1099511627776)⟩, ⟨((120893909365 : Rat) / 1099511627776), ((241787818733 : Rat) / 2199023255552)⟩, ⟨((-633291978001 : Rat) / 1099511627776), ((-633291977999 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082P06AtU_exact : edge q11EdgeS005G020082P06U q11EdgeS005G020082Y = q11EdgeS005G020082P06 := by
  refine q11Edge082_exact q11EdgeS005G020082P06U q11EdgeS005G020082Y q11EdgeS005G020082P06LogArgument q11EdgeS005G020082P06AtanArgument q11EdgeS005G020082P06LogValue q11EdgeS005G020082P06AtanValue q11EdgeS005G020082P06
    q11EdgeS005G020082P06LogArgument_exact q11EdgeS005G020082P06AtanArgument_exact q11EdgeS005G020082P06LogValue_exact q11EdgeS005G020082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P06U = N3.frac (-14332092207753446472399) (23574241182188703245000) := by simp only [q11EdgeS005G020082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (23574241182188703245000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-14332092207753446472399 : Int) * 1 < (0 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P06LogValue.lo = N3.frac (120893909365) (549755813888) := by simp only [q11EdgeS005G020082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P06LogValue.hi = N3.frac (241787818733) (1099511627776) := by simp only [q11EdgeS005G020082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (120893909365 : Int) * (1099511627776 : Int) = (120893909365 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) = N3.frac (120893909365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (241787818733 : Int) * (2199023255552 : Int) = (241787818733 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) = N3.frac (241787818733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P06AtanValue.lo = N3.frac (-633291978001) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P06AtanValue.hi = N3.frac (-633291977999) (1099511627776) := by simp only [q11EdgeS005G020082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((241787818733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1957235436819 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1957235436819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-14332092207753446472399 : Int) * (-1957235436819 : Int) * (51840304591624631366617126666240000 : Int) = (28051278752772502905058591391858781 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) - (1 : Rat))) = N3.frac (28051278752772502905058591391858781) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-633291978001 : Int) * (40500237962206743255169630208 : Int) = (-21837355163981944241871328125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.lo) = N3.frac (-21837355163981944241871328125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((28051278752772502905058591391858781 : Int) * 40500237962206743255169630208 + (-21837355163981944241871328125 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (99464142875614275463291391858781 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.lo)) = N3.frac (99464142875614275463291391858781) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((120893909365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-978617718411 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) - (1 : Rat)) = N3.frac (-978617718411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-14332092207753446472399 : Int) * (-978617718411 : Int) * (25920152295812315683308563333120000 : Int) = (14025639376407749590840925865637989 : Int) * 23574241182188703245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) - (1 : Rat))) = N3.frac (14025639376407749590840925865637989) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-633291977999 : Int) * (40500237962206743255169630208 : Int) = (-21837355163912979669691171875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.hi) = N3.frac (-21837355163912979669691171875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((14025639376407749590840925865637989 : Int) * 40500237962206743255169630208 + (-21837355163912979669691171875 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (49732071503442602238575865637989 : Int) * 25920152295812315683308563333120000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.hi)) = N3.frac (49732071503442602238575865637989) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt79 : (2109593732 : Int) * 51840304591624631366617126666240000 ≤ (99464142875614275463291391858781 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (99464142875614275463291391858781 : Int) * 1099511627776 < ((2109593732 : Int)+1) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.lo))) = N3.frac (2109593732) 1099511627776 := root129_rdn_cert (2109593732 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt83 : ((2109593735 : Int)-1) * 25920152295812315683308563333120000 < (49732071503442602238575865637989 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (49732071503442602238575865637989 : Int) * 1099511627776 ≤ (2109593735 : Int) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.hi))) = N3.frac (2109593735) 1099511627776 := root129_rup_cert (2109593735 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P06.g.lo = N3.frac (527398433) (274877906944) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2109593732 : Int) * 274877906944 = (527398433 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.lo))) = q11EdgeS005G020082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P06.g.hi = N3.frac (2109593735) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2109593735 : Int) * 1099511627776 = (2109593735 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P06AtanValue.hi))) = q11EdgeS005G020082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P06.l.lo = N3.frac (120893909365) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (120893909365 : Int) * 1099511627776 = (120893909365 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.lo) = q11EdgeS005G020082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P06.l.hi = N3.frac (241787818733) (2199023255552) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (241787818733 : Int) * 2199023255552 = (241787818733 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P06LogValue.hi) = q11EdgeS005G020082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P06.a.lo = N3.frac (-633291978001) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-633291978001 : Int) * 1099511627776 = (-633291978001 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P06AtanValue.lo = q11EdgeS005G020082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P06.a.hi = N3.frac (-633291977999) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-633291977999 : Int) * 1099511627776 = (-633291977999 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P06AtanValue.hi = q11EdgeS005G020082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P06_exact : edge (q11EdgeS005G020082X - pinnedEdge 6) q11EdgeS005G020082Y = q11EdgeS005G020082P06 := by
  rw [q11EdgeS005G020082P06U_exact]
  exact q11EdgeS005G020082P06AtU_exact

end Li2Lean.P0.Q11Data
end
