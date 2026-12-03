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

def q11EdgeS005G020082P00U : Rat := ((3348588678888080961351 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082P00LogArgument : Rat := ((498238937057956316824965816161870116355745201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082P00AtanArgument : Rat := ((1116196226296026987117 : Rat) / 7356221032550000000000)
theorem q11EdgeS005G020082P00U_exact : q11EdgeS005G020082X - pinnedEdge 0 = q11EdgeS005G020082P00U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (8 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (3348588678888080961351 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 0) = N3.frac (3348588678888080961351) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P00U = N3.frac (3348588678888080961351) (23574241182188703245000) := by simp only [q11EdgeS005G020082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3348588678888080961351 : Int) * 23574241182188703245000 = (3348588678888080961351 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 0) = q11EdgeS005G020082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P00LogArgument_exact : q11EdgeS005G020082P00U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P00LogArgument := by
  have hBridge1 : q11EdgeS005G020082P00U = N3.frac (3348588678888080961351) (23574241182188703245000) := by simp only [q11EdgeS005G020082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3348588678888080961351 : Int) * (3348588678888080961351 : Int) * (555744847316001828742947680094673530025000000 : Int) = (11213046140377423389443316161870116355745201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00U * q11EdgeS005G020082P00U) = N3.frac (11213046140377423389443316161870116355745201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00U ^ 2) = (q11EdgeS005G020082P00U * q11EdgeS005G020082P00U) := pow_two q11EdgeS005G020082P00U
  have hBridge8 : (q11EdgeS005G020082P00U ^ 2) = N3.frac (11213046140377423389443316161870116355745201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11213046140377423389443316161870116355745201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (498238937057956316824965816161870116355745201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P00U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P00LogArgument = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (498238937057956316824965816161870116355745201 : Int) * 555744847316001828742947680094673530025000000 = (498238937057956316824965816161870116355745201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P00U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P00AtanArgument_exact : q11EdgeS005G020082P00U / q11EdgeS005G020082Y = q11EdgeS005G020082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P00U = N3.frac (3348588678888080961351) (23574241182188703245000) := by simp only [q11EdgeS005G020082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3348588678888080961351 : Int) * 4714848236437740649 * (7356221032550000000000 : Int) = (1116196226296026987117 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00U / q11EdgeS005G020082Y) = N3.frac (1116196226296026987117) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P00AtanArgument = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1116196226296026987117 : Int) * 7356221032550000000000 = (1116196226296026987117 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P00U / q11EdgeS005G020082Y) = q11EdgeS005G020082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P00LogK : Int := 0
def q11EdgeS005G020082P00LogDown : Rat := ((985739242301 : Rat) / 1099511627776)
def q11EdgeS005G020082P00LogUp : Rat := ((492869621151 : Rat) / 549755813888)
def q11EdgeS005G020082P00LogY : Rat := ((-113772385475 : Rat) / 2085250870077)
theorem q11EdgeS005G020082P00LogK_exact : logRed q11EdgeS005G020082P00LogArgument = q11EdgeS005G020082P00LogK := by
  have hBridge1 : q11EdgeS005G020082P00LogArgument = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (33267088368480334103752260842577762734294801 : Int) * 498238937057956316824965816161870116355745201 + (-29824763698258931426691310008193986673237583 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P00LogArgument.num = (498238937057956316824965816161870116355745201 : Int) ∧ q11EdgeS005G020082P00LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (33267088368480334103752260842577762734294801) (-29824763698258931426691310008193986673237583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 498238937057956316824965816161870116355745201 := by decide +kernel
  have hInt6 : (498238937057956316824965816161870116355745201 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 498238937057956316824965816161870116355745201 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (498238937057956316824965816161870116355745201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (498238937057956316824965816161870116355745201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P00LogArgument / pow2z (0 : Int)) = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (498238937057956316824965816161870116355745201 : Int) * 3 ≤ (4 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 555744847316001828742947680094673530025000000 ≤ (498238937057956316824965816161870116355745201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 498238937057956316824965816161870116355745201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P00LogDown_exact : rdn (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK) = q11EdgeS005G020082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogArgument = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (498238937057956316824965816161870116355745201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (498238937057956316824965816161870116355745201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK) = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : (985739242301 : Int) * 555744847316001828742947680094673530025000000 ≤ (498238937057956316824965816161870116355745201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (498238937057956316824965816161870116355745201 : Int) * 1099511627776 < ((985739242301 : Int)+1) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK)) = N3.frac (985739242301) 1099511627776 := root129_rdn_cert (985739242301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P00LogDown = N3.frac (985739242301) (1099511627776) := by simp only [q11EdgeS005G020082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (985739242301 : Int) * 1099511627776 = (985739242301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK)) = q11EdgeS005G020082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P00LogUp_exact : rup (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK) = q11EdgeS005G020082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogArgument = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (498238937057956316824965816161870116355745201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (498238937057956316824965816161870116355745201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK) = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : ((985739242302 : Int)-1) * 555744847316001828742947680094673530025000000 < (498238937057956316824965816161870116355745201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (498238937057956316824965816161870116355745201 : Int) * 1099511627776 ≤ (985739242302 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK)) = N3.frac (985739242302) 1099511627776 := root129_rup_cert (985739242302 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P00LogUp = N3.frac (492869621151) (549755813888) := by simp only [q11EdgeS005G020082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (985739242302 : Int) * 549755813888 = (492869621151 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P00LogArgument / pow2z q11EdgeS005G020082P00LogK)) = q11EdgeS005G020082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P00LogY_exact : logCoordinate q11EdgeS005G020082P00LogDown = q11EdgeS005G020082P00LogY := by
  have hBridge1 : q11EdgeS005G020082P00LogDown = N3.frac (985739242301) (1099511627776) := by simp only [q11EdgeS005G020082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((985739242301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-113772385475 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P00LogDown - (1 : Rat)) = N3.frac (-113772385475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((985739242301 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2085250870077 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P00LogDown + (1 : Rat)) = N3.frac (2085250870077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-113772385475 : Int) * 1099511627776 * (2085250870077 : Int) = (-113772385475 : Int) * 1099511627776 * (2085250870077 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P00LogDown - (1 : Rat)) / (q11EdgeS005G020082P00LogDown + (1 : Rat))) = N3.frac (-113772385475) (2085250870077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P00LogDown = ((q11EdgeS005G020082P00LogDown - (1 : Rat)) / (q11EdgeS005G020082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P00LogDown = N3.frac (-113772385475) (2085250870077) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-113772385475 : Int) * 2085250870077 = (-113772385475 : Int) * 2085250870077 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P00LogDown = q11EdgeS005G020082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P00LogH0 : Rat := ((5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588 : Rat) / 5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713)
def q11EdgeS005G020082P00LogH1 : Rat := ((437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499 : Rat) / 1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497)
def q11EdgeS005G020082P00LogH2 : Rat := ((302096647160498007179339216225395079511215292808241725127561772996203366368 : Rat) / 1507270853777529122890044539744387264281354241071252003920902208546568534965)
def q11EdgeS005G020082P00LogH3 : Rat := ((69488268533444265247051026152903454399516321210317 : Rat) / 485291533697352951195702614280201154138094163154719)
def q11EdgeS005G020082P00LogH4 : Rat := ((1775832611259103288615772 : Rat) / 15943661034241913624615073)
def q11EdgeS005G020082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P00LogP1 : Rat := ((12944155696671990975625 : Rat) / 4348271191156885533985929)
def q11EdgeS005G020082P00LogP2 : Rat := ((167551166699685956046045453691321439344140625 : Rat) / 18907462351844920176455946010916928083302369993041)
def q11EdgeS005G020082P00LogP3 : Rat := ((2168808388919778361342253874657915586702503226939098318720947265625 : Rat) / 82214773842410679430366065804239305324437504058431927486594665920721920089)
def q11EdgeS005G020082P00LogP4 : Rat := ((28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625 : Rat) / 357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681)
def q11EdgeS005G020082P00LogP5 : Rat := ((363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625 : Rat) / 1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649)
def q11EdgeS005G020082P00LogP6 : Rat := ((4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625 : Rat) / 6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921)
theorem q11EdgeS005G020082P00LogH6_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 6 0 = q11EdgeS005G020082P00LogH6 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P00LogH5_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 5 1 = q11EdgeS005G020082P00LogH5 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12944155696671990975625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4348271191156885533985929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH6)) = q11EdgeS005G020082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 5 0 q11EdgeS005G020082P00LogH6 q11EdgeS005G020082P00LogH5 q11EdgeS005G020082P00LogH6_exact hBridge32
theorem q11EdgeS005G020082P00LogH4_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 4 2 = q11EdgeS005G020082P00LogH4 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH4 = N3.frac (1775832611259103288615772) (15943661034241913624615073) := by simp only [q11EdgeS005G020082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47830983102725740873845219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12944155696671990975625 : Int) * (1 : Int) * (47830983102725740873845219 : Int) = (12944155696671990975625 : Int) * 4348271191156885533985929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH5) = N3.frac (12944155696671990975625) (47830983102725740873845219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47830983102725740873845219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15943661034241913624615073 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47830983102725740873845219 + (12944155696671990975625 : Int) * 9) * (15943661034241913624615073 : Int) = (1775832611259103288615772 : Int) * 9 * 47830983102725740873845219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH5)) = N3.frac (1775832611259103288615772) (15943661034241913624615073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15943661034241913624615073 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15943661034241913624615073 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1775832611259103288615772 : Int) * 15943661034241913624615073 = (1775832611259103288615772 : Int) * 15943661034241913624615073 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH5)) = q11EdgeS005G020082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 4 1 q11EdgeS005G020082P00LogH5 q11EdgeS005G020082P00LogH4 q11EdgeS005G020082P00LogH5_exact hBridge32
theorem q11EdgeS005G020082P00LogH3_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 3 3 = q11EdgeS005G020082P00LogH3 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH3 = N3.frac (69488268533444265247051026152903454399516321210317) (485291533697352951195702614280201154138094163154719) := by simp only [q11EdgeS005G020082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P00LogH4 = N3.frac (1775832611259103288615772) (15943661034241913624615073) := by simp only [q11EdgeS005G020082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15943661034241913624615073 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69327361956764707313671802040028736305442023307817 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12944155696671990975625 : Int) * (1775832611259103288615772 : Int) * (69327361956764707313671802040028736305442023307817 : Int) = (22986653811365419054174873267816870582042557500 : Int) * 4348271191156885533985929 * 15943661034241913624615073 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH4) = N3.frac (22986653811365419054174873267816870582042557500) (69327361956764707313671802040028736305442023307817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69327361956764707313671802040028736305442023307817 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (485291533697352951195702614280201154138094163154719 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69327361956764707313671802040028736305442023307817 + (22986653811365419054174873267816870582042557500 : Int) * 7) * (485291533697352951195702614280201154138094163154719 : Int) = (69488268533444265247051026152903454399516321210317 : Int) * 7 * 69327361956764707313671802040028736305442023307817 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH4)) = N3.frac (69488268533444265247051026152903454399516321210317) (485291533697352951195702614280201154138094163154719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485291533697352951195702614280201154138094163154719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (485291533697352951195702614280201154138094163154719 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69488268533444265247051026152903454399516321210317 : Int) * 485291533697352951195702614280201154138094163154719 = (69488268533444265247051026152903454399516321210317 : Int) * 485291533697352951195702614280201154138094163154719 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH4)) = q11EdgeS005G020082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 3 2 q11EdgeS005G020082P00LogH4 q11EdgeS005G020082P00LogH3 q11EdgeS005G020082P00LogH4_exact hBridge32
theorem q11EdgeS005G020082P00LogH2_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 2 4 = q11EdgeS005G020082P00LogH2 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH2 = N3.frac (302096647160498007179339216225395079511215292808241725127561772996203366368) (1507270853777529122890044539744387264281354241071252003920902208546568534965) := by simp only [q11EdgeS005G020082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P00LogH3 = N3.frac (69488268533444265247051026152903454399516321210317) (485291533697352951195702614280201154138094163154719) := by simp only [q11EdgeS005G020082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (485291533697352951195702614280201154138094163154719 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (301454170755505824578008907948877452856270848214250400784180441709313706993 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12944155696671990975625 : Int) * (69488268533444265247051026152903454399516321210317 : Int) * (301454170755505824578008907948877452856270848214250400784180441709313706993 : Int) = (128495280998436520266061655303525330988888918798264868676266257377931875 : Int) * 4348271191156885533985929 * 485291533697352951195702614280201154138094163154719 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH3) = N3.frac (128495280998436520266061655303525330988888918798264868676266257377931875) (301454170755505824578008907948877452856270848214250400784180441709313706993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (301454170755505824578008907948877452856270848214250400784180441709313706993 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1507270853777529122890044539744387264281354241071252003920902208546568534965 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 301454170755505824578008907948877452856270848214250400784180441709313706993 + (128495280998436520266061655303525330988888918798264868676266257377931875 : Int) * 5) * (1507270853777529122890044539744387264281354241071252003920902208546568534965 : Int) = (302096647160498007179339216225395079511215292808241725127561772996203366368 : Int) * 5 * 301454170755505824578008907948877452856270848214250400784180441709313706993 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH3)) = N3.frac (302096647160498007179339216225395079511215292808241725127561772996203366368) (1507270853777529122890044539744387264281354241071252003920902208546568534965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1507270853777529122890044539744387264281354241071252003920902208546568534965 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1507270853777529122890044539744387264281354241071252003920902208546568534965 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (302096647160498007179339216225395079511215292808241725127561772996203366368 : Int) * 1507270853777529122890044539744387264281354241071252003920902208546568534965 = (302096647160498007179339216225395079511215292808241725127561772996203366368 : Int) * 1507270853777529122890044539744387264281354241071252003920902208546568534965 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH3)) = q11EdgeS005G020082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 2 3 q11EdgeS005G020082P00LogH3 q11EdgeS005G020082P00LogH2 q11EdgeS005G020082P00LogH3_exact hBridge32
theorem q11EdgeS005G020082P00LogH1_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 1 5 = q11EdgeS005G020082P00LogH1 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH1 = N3.frac (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499) (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497) := by simp only [q11EdgeS005G020082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P00LogH2 = N3.frac (302096647160498007179339216225395079511215292808241725127561772996203366368) (1507270853777529122890044539744387264281354241071252003920902208546568534965) := by simp only [q11EdgeS005G020082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1507270853777529122890044539744387264281354241071252003920902208546568534965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12944155696671990975625 : Int) * (302096647160498007179339216225395079511215292808241725127561772996203366368 : Int) * (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) = (782077207257613745297103410205087150511919279533585194959685090685993620911979102342908326556000 : Int) * 4348271191156885533985929 * 1507270853777529122890044539744387264281354241071252003920902208546568534965 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH2) = N3.frac (782077207257613745297103410205087150511919279533585194959685090685993620911979102342908326556000) (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 + (782077207257613745297103410205087150511919279533585194959685090685993620911979102342908326556000 : Int) * 3) * (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) = (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499 : Int) * 3 * 1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH2)) = N3.frac (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499) (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499 : Int) * 1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 = (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499 : Int) * 1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH2)) = q11EdgeS005G020082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 1 4 q11EdgeS005G020082P00LogH2 q11EdgeS005G020082P00LogH1 q11EdgeS005G020082P00LogH2_exact hBridge32
theorem q11EdgeS005G020082P00LogH0_exact : hsum (q11EdgeS005G020082P00LogY ^ 2) 0 6 = q11EdgeS005G020082P00LogH0 := by
  have hBridge1 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge8 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P00LogH0 = N3.frac (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588) (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713) := by simp only [q11EdgeS005G020082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P00LogH1 = N3.frac (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499) (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497) := by simp only [q11EdgeS005G020082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12944155696671990975625 : Int) * (437716905924009107144136709966140173406199423789975597202173237311279673107433475556617770356856499 : Int) * (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) = (5665875781345900438055082709332086877958808189005669164441450909980390919813674521915965979338600169612784507171131836875 : Int) * 4348271191156885533985929 * 1310804486150254480196518819667805258767062513531326036021640656661781038459564489362824586090901497 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH1) = N3.frac (5665875781345900438055082709332086877958808189005669164441450909980390919813674521915965979338600169612784507171131836875) (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 + (5665875781345900438055082709332086877958808189005669164441450909980390919813674521915965979338600169612784507171131836875 : Int) * 1) * (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) = (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588 : Int) * 1 * 5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH1)) = N3.frac (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588) (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588 : Int) * 5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 = (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588 : Int) * 5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P00LogY ^ 2) * q11EdgeS005G020082P00LogH1)) = q11EdgeS005G020082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 0 5 q11EdgeS005G020082P00LogH1 q11EdgeS005G020082P00LogH0 q11EdgeS005G020082P00LogH1_exact hBridge32
theorem q11EdgeS005G020082P00LogP0_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P00LogP0 := by
  have hBridge1 : q11EdgeS005G020082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P00LogP1_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P00LogP1 := by
  have hBridge1 : q11EdgeS005G020082P00LogP1 = N3.frac (12944155696671990975625) (4348271191156885533985929) := by simp only [q11EdgeS005G020082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge10 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12944155696671990975625 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 1 * 4348271191156885533985929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogP0 * (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12944155696671990975625 : Int) * 4348271191156885533985929 = (12944155696671990975625 : Int) * 4348271191156885533985929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P00LogP0 * (q11EdgeS005G020082P00LogY ^ 2)) = q11EdgeS005G020082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 0 q11EdgeS005G020082P00LogP0 q11EdgeS005G020082P00LogP1 q11EdgeS005G020082P00LogP0_exact hBridge19
theorem q11EdgeS005G020082P00LogP2_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P00LogP2 := by
  have hBridge1 : q11EdgeS005G020082P00LogP2 = N3.frac (167551166699685956046045453691321439344140625) (18907462351844920176455946010916928083302369993041) := by simp only [q11EdgeS005G020082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P00LogP1 = N3.frac (12944155696671990975625) (4348271191156885533985929) := by simp only [q11EdgeS005G020082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge10 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge9.trans hBridge8
  have hInt11 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18907462351844920176455946010916928083302369993041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12944155696671990975625 : Int) * (12944155696671990975625 : Int) * (18907462351844920176455946010916928083302369993041 : Int) = (167551166699685956046045453691321439344140625 : Int) * 4348271191156885533985929 * 4348271191156885533985929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogP1 * (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (167551166699685956046045453691321439344140625) (18907462351844920176455946010916928083302369993041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18907462351844920176455946010916928083302369993041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18907462351844920176455946010916928083302369993041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (167551166699685956046045453691321439344140625 : Int) * 18907462351844920176455946010916928083302369993041 = (167551166699685956046045453691321439344140625 : Int) * 18907462351844920176455946010916928083302369993041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P00LogP1 * (q11EdgeS005G020082P00LogY ^ 2)) = q11EdgeS005G020082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 1 q11EdgeS005G020082P00LogP1 q11EdgeS005G020082P00LogP2 q11EdgeS005G020082P00LogP1_exact hBridge19
theorem q11EdgeS005G020082P00LogP3_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P00LogP3 := by
  have hBridge1 : q11EdgeS005G020082P00LogP3 = N3.frac (2168808388919778361342253874657915586702503226939098318720947265625) (82214773842410679430366065804239305324437504058431927486594665920721920089) := by simp only [q11EdgeS005G020082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P00LogP2 = N3.frac (167551166699685956046045453691321439344140625) (18907462351844920176455946010916928083302369993041) := by simp only [q11EdgeS005G020082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge10 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge9.trans hBridge8
  have hInt11 : (18907462351844920176455946010916928083302369993041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (82214773842410679430366065804239305324437504058431927486594665920721920089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (167551166699685956046045453691321439344140625 : Int) * (12944155696671990975625 : Int) * (82214773842410679430366065804239305324437504058431927486594665920721920089 : Int) = (2168808388919778361342253874657915586702503226939098318720947265625 : Int) * 18907462351844920176455946010916928083302369993041 * 4348271191156885533985929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogP2 * (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (2168808388919778361342253874657915586702503226939098318720947265625) (82214773842410679430366065804239305324437504058431927486594665920721920089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82214773842410679430366065804239305324437504058431927486594665920721920089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (82214773842410679430366065804239305324437504058431927486594665920721920089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2168808388919778361342253874657915586702503226939098318720947265625 : Int) * 82214773842410679430366065804239305324437504058431927486594665920721920089 = (2168808388919778361342253874657915586702503226939098318720947265625 : Int) * 82214773842410679430366065804239305324437504058431927486594665920721920089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P00LogP2 * (q11EdgeS005G020082P00LogY ^ 2)) = q11EdgeS005G020082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 2 q11EdgeS005G020082P00LogP2 q11EdgeS005G020082P00LogP3 q11EdgeS005G020082P00LogP2_exact hBridge19
theorem q11EdgeS005G020082P00LogP4_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P00LogP4 := by
  have hBridge1 : q11EdgeS005G020082P00LogP4 = N3.frac (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625) (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681) := by simp only [q11EdgeS005G020082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P00LogP3 = N3.frac (2168808388919778361342253874657915586702503226939098318720947265625) (82214773842410679430366065804239305324437504058431927486594665920721920089) := by simp only [q11EdgeS005G020082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge10 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge9.trans hBridge8
  have hInt11 : (82214773842410679430366065804239305324437504058431927486594665920721920089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2168808388919778361342253874657915586702503226939098318720947265625 : Int) * (12944155696671990975625 : Int) * (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 : Int) = (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625 : Int) * 82214773842410679430366065804239305324437504058431927486594665920721920089 * 4348271191156885533985929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogP3 * (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625) (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625 : Int) * 357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 = (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625 : Int) * 357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P00LogP3 * (q11EdgeS005G020082P00LogY ^ 2)) = q11EdgeS005G020082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 3 q11EdgeS005G020082P00LogP3 q11EdgeS005G020082P00LogP4 q11EdgeS005G020082P00LogP3_exact hBridge19
theorem q11EdgeS005G020082P00LogP5_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P00LogP5 := by
  have hBridge1 : q11EdgeS005G020082P00LogP5 = N3.frac (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625) (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649) := by simp only [q11EdgeS005G020082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P00LogP4 = N3.frac (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625) (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681) := by simp only [q11EdgeS005G020082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge10 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge9.trans hBridge8
  have hInt11 : (357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28073393462425952028239767998028473058870198160679219567476288444510555305151519775390625 : Int) * (12944155696671990975625 : Int) * (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 : Int) = (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625 : Int) * 357492132586433040053596041727583252391017049144907100733174724544122101398063042553497614388427681 * 4348271191156885533985929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogP4 * (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625) (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625 : Int) * 1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 = (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625 : Int) * 1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P00LogP4 * (q11EdgeS005G020082P00LogY ^ 2)) = q11EdgeS005G020082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 4 q11EdgeS005G020082P00LogP4 q11EdgeS005G020082P00LogP5 q11EdgeS005G020082P00LogP4_exact hBridge19
theorem q11EdgeS005G020082P00LogP6_exact : (q11EdgeS005G020082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P00LogP6 := by
  have hBridge1 : q11EdgeS005G020082P00LogP6 = N3.frac (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625) (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921) := by simp only [q11EdgeS005G020082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P00LogP5 = N3.frac (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625) (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649) := by simp only [q11EdgeS005G020082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge10 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge9.trans hBridge8
  have hInt11 : (1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (363386375911575115986482658068175065563576025533563855715414764683762265976180624578798488581066226959228515625 : Int) * (12944155696671990975625 : Int) * (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 : Int) = (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625 : Int) * 1554472741190824449632191841042112230746065333164303393103207625684964662256569352027157677840325220808522366222007088100649 * 4348271191156885533985929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P00LogP5 * (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625) (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625 : Int) * 6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 = (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625 : Int) * 6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P00LogP5 * (q11EdgeS005G020082P00LogY ^ 2)) = q11EdgeS005G020082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00LogY ^ 2) 5 q11EdgeS005G020082P00LogP5 q11EdgeS005G020082P00LogP6 q11EdgeS005G020082P00LogP5_exact hBridge19
def q11EdgeS005G020082P00LogPositive : QI := ⟨((-15012391737 : Rat) / 137438953472), ((-60049566947 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082P00LogPositive_exact : logPos q11EdgeS005G020082P00LogArgument q11EdgeS005G020082P00LogK = q11EdgeS005G020082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P00LogArgument q11EdgeS005G020082P00LogK q11EdgeS005G020082P00LogDown q11EdgeS005G020082P00LogUp q11EdgeS005G020082P00LogY q11EdgeS005G020082P00LogH0 q11EdgeS005G020082P00LogP6 q11EdgeS005G020082P00LogPositive
    q11EdgeS005G020082P00LogDown_exact q11EdgeS005G020082P00LogUp_exact q11EdgeS005G020082P00LogY_exact q11EdgeS005G020082P00LogH0_exact q11EdgeS005G020082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P00LogDown = N3.frac (985739242301) (1099511627776) := by simp only [q11EdgeS005G020082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P00LogUp = N3.frac (492869621151) (549755813888) := by simp only [q11EdgeS005G020082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P00LogY = N3.frac (-113772385475) (2085250870077) := by simp only [q11EdgeS005G020082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P00LogH0 = N3.frac (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588) (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713) := by simp only [q11EdgeS005G020082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P00LogP6 = N3.frac (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625) (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921) := by simp only [q11EdgeS005G020082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (985739242301 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2085250870077 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-113772385475 : Int) * 1 < (0 : Int) * 2085250870077 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082P00LogY) = N3.frac (113772385475) (2085250870077) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113772385475) (2085250870077))
  have hInt18 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-113772385475 : Int) * (5705399260147702215756091833197076932946865029791451443876202745088184152527234631954827451393864409800861460654530454872588 : Int) * (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) = (-649116883914304181926513698625997238458461455862230372532428666893426050269114733982534381587094567681746978088658784716891173946859300 : Int) * 2085250870077 * 5699733384366356315318036750487744846068906221602445774711761294178203761607420957432911485414525809631248676147359323035713 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0) = N3.frac (-649116883914304181926513698625997238458461455862230372532428666893426050269114733982534381587094567681746978088658784716891173946859300) (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-649116883914304181926513698625997238458461455862230372532428666893426050269114733982534381587094567681746978088658784716891173946859300 : Int) * (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) = (-1298233767828608363853027397251994476916922911724460745064857333786852100538229467965068763174189135363493956177317569433782347893718600 : Int) * 1 * 11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) = N3.frac (-1298233767828608363853027397251994476916922911724460745064857333786852100538229467965068763174189135363493956177317569433782347893718600) (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14094771642487979470010866415279649458924102958639060595809326499772816196835774571398869778665634284195316464542031186615220367574505208934316424404670777399917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (113772385475 : Int) * (4703729827848804595205942518360617646947312301110687816000567667869259273916816631675386417724728010479392666050038397312164306640625 : Int) * (14094771642487979470010866415279649458924102958639060595809326499772816196835774571398869778665634284195316464542031186615220367574505208934316424404670777399917 : Int) = (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * 2085250870077 * 6759269037958735273942383632328174460483420647215381430807767570719497215167388126221465570205747683150216785637626658379537381456304502374901767921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) = N3.frac (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875) (14094771642487979470010866415279649458924102958639060595809326499772816196835774571398869778665634284195316464542031186615220367574505208934316424404670777399917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2085250870077 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-113772385475 : Int) * (-113772385475 : Int) * (4348271191156885533985929 : Int) = (12944155696671990975625 : Int) * 2085250870077 * 2085250870077 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) = N3.frac (12944155696671990975625) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082P00LogY ^ 2) = (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogY) := pow_two q11EdgeS005G020082P00LogY
  have hBridge39 : (q11EdgeS005G020082P00LogY ^ 2) = N3.frac (12944155696671990975625) (4348271191156885533985929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4348271191156885533985929 - (12944155696671990975625 : Int) * 1) * (4348271191156885533985929 : Int) = (4335327035460213543010304 : Int) * 1 * 4348271191156885533985929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2)) = N3.frac (4335327035460213543010304) (4348271191156885533985929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14094771642487979470010866415279649458924102958639060595809326499772816196835774571398869778665634284195316464542031186615220367574505208934316424404670777399917 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4348271191156885533985929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (14052813606609159094579579338421968326158032950809688460199858621624016356632286955528155092048275774622513368716000932867098691637599279932648748054820046241792 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4335327035460213543010304 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * 4348271191156885533985929 * (14052813606609159094579579338421968326158032950809688460199858621624016356632286955528155092048275774622513368716000932867098691637599279932648748054820046241792 : Int) = (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * 14094771642487979470010866415279649458924102958639060595809326499772816196835774571398869778665634284195316464542031186615220367574505208934316424404670777399917 * (4335327035460213543010304 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))) = N3.frac (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875) (14052813606609159094579579338421968326158032950809688460199858621624016356632286955528155092048275774622513368716000932867098691637599279932648748054820046241792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14052813606609159094579579338421968326158032950809688460199858621624016356632286955528155092048275774622513368716000932867098691637599279932648748054820046241792 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) = (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * 1 * 14052813606609159094579579338421968326158032950809688460199858621624016356632286955528155092048275774622513368716000932867098691637599279932648748054820046241792 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2)))) = N3.frac (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875) (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G020082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G020082P00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((492869621151 : Int) * 1099511627776 - (985739242301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082P00LogUp - q11EdgeS005G020082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (985739242301 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (985739242301 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (985739242301 : Int) = (1 : Int) * 1099511627776 * (985739242301 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P00LogUp - q11EdgeS005G020082P00LogDown) / q11EdgeS005G020082P00LogDown) = N3.frac (1) (985739242301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1298233767828608363853027397251994476916922911724460745064857333786852100538229467965068763174189135363493956177317569433782347893718600 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 - (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * 11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901) * (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) = (-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475 : Int) * 11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) = N3.frac (-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475) (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475 : Int) * 1 + (0 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) * (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) = (-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogK : Rat) * L2.lo)) = N3.frac (-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475) (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (638764254845870867935435424473725833007183315945894930009084482801091652574194861614916140547648898846477880396181860584868122347163603633302215820673638465536 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1298233767828608363853027397251994476916922911724460745064857333786852100538229467965068763174189135363493956177317569433782347893718600 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 + (535154563144269586423721829209616455987577072137174444844402457527643138014782674903863158586957127647791301945732914177550761401653289794921875 : Int) * 11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901) * (638764254845870867935435424473725833007183315945894930009084482801091652574194861614916140547648898846477880396181860584868122347163603633302215820673638465536 : Int) = (-69771916760513304839508723015172274047542424554077883358638001420306073329925183835859265917272072189153725280113814297844472929889629871990577341399646863975 : Int) * 11885373998956868375843139896926031694390759131692218624908912562570230948580868839586983055315966439547934168464235424626178242194059901 * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) = N3.frac (-69771916760513304839508723015172274047542424554077883358638001420306073329925183835859265917272072189153725280113814297844472929889629871990577341399646863975) (638764254845870867935435424473725833007183315945894930009084482801091652574194861614916140547648898846477880396181860584868122347163603633302215820673638465536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (638764254845870867935435424473725833007183315945894930009084482801091652574194861614916140547648898846477880396181860584868122347163603633302215820673638465536 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (985739242301 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-69771916760513304839508723015172274047542424554077883358638001420306073329925183835859265917272072189153725280113814297844472929889629871990577341399646863975 : Int) * 985739242301 + (1 : Int) * 638764254845870867935435424473725833007183315945894930009084482801091652574194861614916140547648898846477880396181860584868122347163603633302215820673638465536) * (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) = (-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629 : Int) * 638764254845870867935435424473725833007183315945894930009084482801091652574194861614916140547648898846477880396181860584868122347163603633302215820673638465536 * 985739242301 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogUp - q11EdgeS005G020082P00LogDown) / q11EdgeS005G020082P00LogDown)) = N3.frac (-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629) (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629 : Int) * 1 + (0 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) * (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Int) = (-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogUp - q11EdgeS005G020082P00LogDown) / q11EdgeS005G020082P00LogDown)) + ((q11EdgeS005G020082P00LogK : Rat) * L2.hi)) = N3.frac (-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629) (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Nat) := by decide +kernel
  have hInt114 : (-120099133896 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 ≤ (-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-767491084365647423543722241706067861966625089327768692099162289972256495434092077480727954655342601807008151995507252858893093694614283693419154061975705347475 : Int) * 1099511627776 < ((-120099133896 : Int)+1) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogK : Rat) * L2.lo))) = N3.frac (-120099133896) 1099511627776 := root129_rdn_cert (-120099133896 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 : Nat) := by decide +kernel
  have hInt118 : ((-120099133894 : Int)-1) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 < (-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-767491084358518294918785255235655741011414653749237943704200244178072372357503394877764068550909172280677493657642901167664001957275013067145420664072537643629 : Int) * 1099511627776 ≤ (-120099133894 : Int) * 7026406803304579547289789669210984163079016475404844230099929310812008178316143477764077546024137887311256684358000466433549345818799639966324374027410023120896 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogUp - q11EdgeS005G020082P00LogDown) / q11EdgeS005G020082P00LogDown)) + ((q11EdgeS005G020082P00LogK : Rat) * L2.hi))) = N3.frac (-120099133894) 1099511627776 := root129_rup_cert (-120099133894 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082P00LogPositive.lo = N3.frac (-15012391737) (137438953472) := by simp only [q11EdgeS005G020082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082P00LogPositive.hi = N3.frac (-60049566947) (549755813888) := by simp only [q11EdgeS005G020082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-120099133896 : Int) * 137438953472 = (-15012391737 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogK : Rat) * L2.lo))) = q11EdgeS005G020082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-120099133894 : Int) * 549755813888 = (-60049566947 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082P00LogY * q11EdgeS005G020082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P00LogY) * q11EdgeS005G020082P00LogP6) / ((1 : Rat) - (q11EdgeS005G020082P00LogY ^ 2))))) + ((q11EdgeS005G020082P00LogUp - q11EdgeS005G020082P00LogDown) / q11EdgeS005G020082P00LogDown)) + ((q11EdgeS005G020082P00LogK : Rat) * L2.hi))) = q11EdgeS005G020082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082P00LogValue : QI := ⟨((-15012391737 : Rat) / 137438953472), ((-60049566947 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082P00LogValue_exact : logI q11EdgeS005G020082P00LogArgument = q11EdgeS005G020082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P00LogArgument q11EdgeS005G020082P00LogK q11EdgeS005G020082P00LogPositive q11EdgeS005G020082P00LogValue q11EdgeS005G020082P00LogK_exact q11EdgeS005G020082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P00LogArgument = N3.frac (498238937057956316824965816161870116355745201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (498238937057956316824965816161870116355745201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P00LogPositive.lo = N3.frac (-15012391737) (137438953472) := by simp only [q11EdgeS005G020082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P00LogPositive.hi = N3.frac (-60049566947) (549755813888) := by simp only [q11EdgeS005G020082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P00LogValue.lo = N3.frac (-15012391737) (137438953472) := by simp only [q11EdgeS005G020082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P00LogValue.hi = N3.frac (-60049566947) (549755813888) := by simp only [q11EdgeS005G020082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-15012391737 : Int) * 137438953472 = (-15012391737 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P00LogPositive.lo = q11EdgeS005G020082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-60049566947 : Int) * 549755813888 = (-60049566947 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P00LogPositive.hi = q11EdgeS005G020082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P00AtanMagnitude : Rat := ((1116196226296026987117 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082P00AtanReduced : Rat := ((1116196226296026987117 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082P00AtanRatio : Rat := ((-2891436127365892051532 : Rat) / 30541080356496026987117)
def q11EdgeS005G020082P00AtanDown : Rat := ((-104094799723 : Rat) / 1099511627776)
def q11EdgeS005G020082P00AtanUp : Rat := ((-52047399861 : Rat) / 549755813888)
def q11EdgeS005G020082P00AtanIndex : Nat := 1
theorem q11EdgeS005G020082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P00AtanArgument = q11EdgeS005G020082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P00AtanArgument = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 7356221032550000000000 ≤ (1116196226296026987117 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P00AtanMagnitude = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1116196226296026987117 : Int) * 7356221032550000000000 = (1116196226296026987117 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P00AtanArgument = q11EdgeS005G020082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P00AtanMagnitude = q11EdgeS005G020082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P00AtanMagnitude = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1116196226296026987117 : Int) * 1 ≤ (1 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P00AtanReduced = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1116196226296026987117 : Int) * 7356221032550000000000 = (1116196226296026987117 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P00AtanMagnitude = q11EdgeS005G020082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P00AtanIndex_exact : atIdx q11EdgeS005G020082P00AtanReduced = q11EdgeS005G020082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P00AtanReduced = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 7356221032550000000000 ≤ (1116196226296026987117 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1116196226296026987117 : Int) * 8 < (3 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G020082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G020082P00AtanIndex]
theorem q11EdgeS005G020082P00AtanRatio_exact : (q11EdgeS005G020082P00AtanReduced - (q11EdgeS005G020082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P00AtanReduced * ((q11EdgeS005G020082P00AtanIndex : Rat) / 4)) = q11EdgeS005G020082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P00AtanReduced = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G020082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G020082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1116196226296026987117 : Int) * 4 - (1 : Int) * 7356221032550000000000) * (7356221032550000000000 : Int) = (-722859031841473012883 : Int) * 7356221032550000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P00AtanReduced - ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-722859031841473012883) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1116196226296026987117 : Int) * (1 : Int) * (29424884130200000000000 : Int) = (1116196226296026987117 : Int) * 7356221032550000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P00AtanReduced * ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1116196226296026987117) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 29424884130200000000000 + (1116196226296026987117 : Int) * 1) * (29424884130200000000000 : Int) = (30541080356496026987117 : Int) * 1 * 29424884130200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P00AtanReduced * ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (30541080356496026987117) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30541080356496026987117 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30541080356496026987117 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-722859031841473012883 : Int) * 29424884130200000000000 * (30541080356496026987117 : Int) = (-2891436127365892051532 : Int) * 7356221032550000000000 * (30541080356496026987117 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P00AtanReduced - ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P00AtanReduced * ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2891436127365892051532) (30541080356496026987117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P00AtanRatio = N3.frac (-2891436127365892051532) (30541080356496026987117) := by simp only [q11EdgeS005G020082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (30541080356496026987117 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (30541080356496026987117 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2891436127365892051532 : Int) * 30541080356496026987117 = (-2891436127365892051532 : Int) * 30541080356496026987117 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P00AtanReduced - ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P00AtanReduced * ((q11EdgeS005G020082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P00AtanDown_exact : rdn q11EdgeS005G020082P00AtanRatio = q11EdgeS005G020082P00AtanDown := by
  have hBridge1 : q11EdgeS005G020082P00AtanRatio = N3.frac (-2891436127365892051532) (30541080356496026987117) := by simp only [q11EdgeS005G020082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30541080356496026987117 : Nat) := by decide +kernel
  have hInt3 : (-104094799723 : Int) * 30541080356496026987117 ≤ (-2891436127365892051532 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2891436127365892051532 : Int) * 1099511627776 < ((-104094799723 : Int)+1) * 30541080356496026987117 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P00AtanRatio) = N3.frac (-104094799723) 1099511627776 := root129_rdn_cert (-104094799723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-104094799723 : Int) * 1099511627776 = (-104094799723 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P00AtanRatio) = q11EdgeS005G020082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P00AtanUp_exact : rup q11EdgeS005G020082P00AtanRatio = q11EdgeS005G020082P00AtanUp := by
  have hBridge1 : q11EdgeS005G020082P00AtanRatio = N3.frac (-2891436127365892051532) (30541080356496026987117) := by simp only [q11EdgeS005G020082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30541080356496026987117 : Nat) := by decide +kernel
  have hInt3 : ((-104094799722 : Int)-1) * 30541080356496026987117 < (-2891436127365892051532 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2891436127365892051532 : Int) * 1099511627776 ≤ (-104094799722 : Int) * 30541080356496026987117 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P00AtanRatio) = N3.frac (-104094799722) 1099511627776 := root129_rup_cert (-104094799722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P00AtanUp = N3.frac (-52047399861) (549755813888) := by simp only [q11EdgeS005G020082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-104094799722 : Int) * 549755813888 = (-52047399861 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P00AtanRatio) = q11EdgeS005G020082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P00AtanH0 : Rat := ((8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G020082P00AtanH1 : Rat := ((2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G020082P00AtanH2 : Rat := ((1216640228963085271202559267064577580575865777980775813118501299210563438413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G020082P00AtanH3 : Rat := ((143687390642130906456158490017488048608964702009999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082P00AtanH4 : Rat := ((13200662469796577593877375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P00AtanP1 : Rat := ((10835727329371480876729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P00AtanP2 : Rat := ((117412986756488005217484608895457346493739441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P00AtanP3 : Rat := ((1272255109420408825455463195452547182188582955629801350652366368489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P00AtanP4 : Rat := ((13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P00AtanP5 : Rat := ((149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P00AtanP6 : Rat := ((1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P00AtanH6_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 6 0 = q11EdgeS005G020082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P00AtanH5_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 5 1 = q11EdgeS005G020082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10835727329371480876729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH6)) = q11EdgeS005G020082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P00AtanDown ^ 2) 5 0 q11EdgeS005G020082P00AtanH6 q11EdgeS005G020082P00AtanH5 q11EdgeS005G020082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7010c1509b77d9b3 : q11EdgeS005G020082P00AtanH4 = N3.frac (13200662469796577593877375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanH4_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 4 2 = q11EdgeS005G020082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH4 = N3.frac (13200662469796577593877375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7010c1509b77d9b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10835727329371480876729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10835727329371480876729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH5) = N3.frac (-10835727329371480876729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10835727329371480876729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13200662469796577593877375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH5)) = N3.frac (13200662469796577593877375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13200662469796577593877375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13200662469796577593877375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH5)) = q11EdgeS005G020082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P00AtanDown ^ 2) 4 1 q11EdgeS005G020082P00AtanH5 q11EdgeS005G020082P00AtanH4 q11EdgeS005G020082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf85d9c190af6e60 : q11EdgeS005G020082P00AtanH3 = N3.frac (143687390642130906456158490017488048608964702009999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanH3_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 3 3 = q11EdgeS005G020082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH3 = N3.frac (143687390642130906456158490017488048608964702009999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf85d9c190af6e60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P00AtanH4 = N3.frac (13200662469796577593877375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7010c1509b77d9b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10835727329371480876729 : Int) * (13200662469796577593877375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-143038779089783206572329774489138619567517106375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH4) = N3.frac (-143038779089783206572329774489138619567517106375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-143038779089783206572329774489138619567517106375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143687390642130906456158490017488048608964702009999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH4)) = N3.frac (143687390642130906456158490017488048608964702009999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143687390642130906456158490017488048608964702009999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143687390642130906456158490017488048608964702009999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH4)) = q11EdgeS005G020082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P00AtanDown ^ 2) 3 2 q11EdgeS005G020082P00AtanH4 q11EdgeS005G020082P00AtanH3 q11EdgeS005G020082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_319e2450c6eb4f16 : q11EdgeS005G020082P00AtanH2 = N3.frac (1216640228963085271202559267064577580575865777980775813118501299210563438413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanH2_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 2 4 = q11EdgeS005G020082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH2 = N3.frac (1216640228963085271202559267064577580575865777980775813118501299210563438413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_319e2450c6eb4f16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P00AtanH3 = N3.frac (143687390642130906456158490017488048608964702009999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf85d9c190af6e60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10835727329371480876729 : Int) * (143687390642130906456158490017488048608964702009999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1556957385667013839733180190052990178516112510805624971954359657044413271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH3) = N3.frac (-1556957385667013839733180190052990178516112510805624971954359657044413271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1556957385667013839733180190052990178516112510805624971954359657044413271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216640228963085271202559267064577580575865777980775813118501299210563438413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH3)) = N3.frac (1216640228963085271202559267064577580575865777980775813118501299210563438413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216640228963085271202559267064577580575865777980775813118501299210563438413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216640228963085271202559267064577580575865777980775813118501299210563438413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH3)) = q11EdgeS005G020082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P00AtanDown ^ 2) 2 3 q11EdgeS005G020082P00AtanH3 q11EdgeS005G020082P00AtanH2 q11EdgeS005G020082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0ff14b6dbc24680 : q11EdgeS005G020082P00AtanH1 = N3.frac (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanH1_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 1 5 = q11EdgeS005G020082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH1 = N3.frac (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0ff14b6dbc24680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P00AtanH2 = N3.frac (1216640228963085271202559267064577580575865777980775813118501299210563438413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_319e2450c6eb4f16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10835727329371480876729 : Int) * (1216640228963085271202559267064577580575865777980775813118501299210563438413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13183181778988078984245926359996966350364341302194499174732867505742767097301218150556734036391077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH2) = N3.frac (-13183181778988078984245926359996966350364341302194499174732867505742767097301218150556734036391077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13183181778988078984245926359996966350364341302194499174732867505742767097301218150556734036391077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH2)) = N3.frac (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH2)) = q11EdgeS005G020082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P00AtanDown ^ 2) 1 4 q11EdgeS005G020082P00AtanH2 q11EdgeS005G020082P00AtanH1 q11EdgeS005G020082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_550d657dd8ca50c2 : q11EdgeS005G020082P00AtanH0 = N3.frac (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanH0_exact : hsum (-q11EdgeS005G020082P00AtanDown ^ 2) 0 6 = q11EdgeS005G020082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge8 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (-10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P00AtanH0 = N3.frac (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_550d657dd8ca50c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P00AtanH1 = N3.frac (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0ff14b6dbc24680
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10835727329371480876729 : Int) * (2453881844709663066182004144265835726015759382019739450114100189528921016179338617125964476375354203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26589594567769000335672399460296056067607704273981666506364187641635143388388059263328575015528920137415739774418355041987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH1) = N3.frac (-26589594567769000335672399460296056067607704273981666506364187641635143388388059263328575015528920137415739774418355041987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26589594567769000335672399460296056067607704273981666506364187641635143388388059263328575015528920137415739774418355041987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH1)) = N3.frac (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P00AtanDown ^ 2)) * q11EdgeS005G020082P00AtanH1)) = q11EdgeS005G020082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P00AtanDown ^ 2) 0 5 q11EdgeS005G020082P00AtanH1 q11EdgeS005G020082P00AtanH0 q11EdgeS005G020082P00AtanH1_exact hBridge33
theorem q11EdgeS005G020082P00AtanP0_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7cb70e41f91ab3dc : q11EdgeS005G020082P00AtanP1 = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanP1_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP1 = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cb70e41f91ab3dc
  have hBridge2 : q11EdgeS005G020082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge10 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10835727329371480876729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P00AtanP0 * (q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10835727329371480876729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10835727329371480876729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P00AtanP0 * (q11EdgeS005G020082P00AtanDown ^ 2)) = q11EdgeS005G020082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00AtanDown ^ 2) 0 q11EdgeS005G020082P00AtanP0 q11EdgeS005G020082P00AtanP1 q11EdgeS005G020082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f382e712e3f0ab2 : q11EdgeS005G020082P00AtanP2 = N3.frac (117412986756488005217484608895457346493739441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanP2_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP2 = N3.frac (117412986756488005217484608895457346493739441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f382e712e3f0ab2
  have hBridge2 : q11EdgeS005G020082P00AtanP1 = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cb70e41f91ab3dc
  have hBridge3 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge10 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10835727329371480876729 : Int) * (10835727329371480876729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (117412986756488005217484608895457346493739441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P00AtanP1 * (q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (117412986756488005217484608895457346493739441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117412986756488005217484608895457346493739441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (117412986756488005217484608895457346493739441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P00AtanP1 * (q11EdgeS005G020082P00AtanDown ^ 2)) = q11EdgeS005G020082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00AtanDown ^ 2) 1 q11EdgeS005G020082P00AtanP1 q11EdgeS005G020082P00AtanP2 q11EdgeS005G020082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6dac688833c0e4e2 : q11EdgeS005G020082P00AtanP3 = N3.frac (1272255109420408825455463195452547182188582955629801350652366368489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanP3_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP3 = N3.frac (1272255109420408825455463195452547182188582955629801350652366368489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6dac688833c0e4e2
  have hBridge2 : q11EdgeS005G020082P00AtanP2 = N3.frac (117412986756488005217484608895457346493739441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f382e712e3f0ab2
  have hBridge3 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge10 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117412986756488005217484608895457346493739441 : Int) * (10835727329371480876729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1272255109420408825455463195452547182188582955629801350652366368489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P00AtanP2 * (q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (1272255109420408825455463195452547182188582955629801350652366368489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1272255109420408825455463195452547182188582955629801350652366368489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1272255109420408825455463195452547182188582955629801350652366368489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P00AtanP2 * (q11EdgeS005G020082P00AtanDown ^ 2)) = q11EdgeS005G020082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00AtanDown ^ 2) 2 q11EdgeS005G020082P00AtanP2 q11EdgeS005G020082P00AtanP3 q11EdgeS005G020082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c1fc5d0612864f4 : q11EdgeS005G020082P00AtanP4 = N3.frac (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanP4_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP4 = N3.frac (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c1fc5d0612864f4
  have hBridge2 : q11EdgeS005G020082P00AtanP3 = N3.frac (1272255109420408825455463195452547182188582955629801350652366368489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6dac688833c0e4e2
  have hBridge3 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge10 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1272255109420408825455463195452547182188582955629801350652366368489 : Int) * (10835727329371480876729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P00AtanP3 * (q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P00AtanP3 * (q11EdgeS005G020082P00AtanDown ^ 2)) = q11EdgeS005G020082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00AtanDown ^ 2) 3 q11EdgeS005G020082P00AtanP3 q11EdgeS005G020082P00AtanP4 q11EdgeS005G020082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2896dc3ec8ea9eff : q11EdgeS005G020082P00AtanP5 = N3.frac (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanP5_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP5 = N3.frac (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2896dc3ec8ea9eff
  have hBridge2 : q11EdgeS005G020082P00AtanP4 = N3.frac (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c1fc5d0612864f4
  have hBridge3 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge10 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13785809459079227703810996716844638625292274477257086191476462949657191150545807598992481 : Int) * (10835727329371480876729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P00AtanP4 * (q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P00AtanP4 * (q11EdgeS005G020082P00AtanDown ^ 2)) = q11EdgeS005G020082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00AtanDown ^ 2) 4 q11EdgeS005G020082P00AtanP4 q11EdgeS005G020082P00AtanP5 q11EdgeS005G020082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a9d059b706ea76d : q11EdgeS005G020082P00AtanP6 = N3.frac (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanP6_exact : (q11EdgeS005G020082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P00AtanP6 = N3.frac (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a9d059b706ea76d
  have hBridge2 : q11EdgeS005G020082P00AtanP5 = N3.frac (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2896dc3ec8ea9eff
  have hBridge3 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104094799723 : Int) * (-104094799723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10835727329371480876729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P00AtanDown ^ 2) = (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanDown) := pow_two q11EdgeS005G020082P00AtanDown
  have hBridge10 : (q11EdgeS005G020082P00AtanDown ^ 2) = N3.frac (10835727329371480876729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149379272313252659390676427331926659994093276084790549240572008993393973354852699425382996070962326298958874649 : Int) * (10835727329371480876729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P00AtanP5 * (q11EdgeS005G020082P00AtanDown ^ 2)) = N3.frac (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P00AtanP5 * (q11EdgeS005G020082P00AtanDown ^ 2)) = q11EdgeS005G020082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P00AtanDown ^ 2) 5 q11EdgeS005G020082P00AtanP5 q11EdgeS005G020082P00AtanP6 q11EdgeS005G020082P00AtanP5_exact hBridge19
def q11EdgeS005G020082P00AtanSeries : QI := ⟨((-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667 : Rat) / (45045 * 2 ^ 520)), ((-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G020082P00AtanShifted : QI := ⟨((2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082P00AtanPositive : QI := ⟨((2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082P00AtanValue : QI := ⟨((165571431195 : Rat) / 1099511627776), ((165571431197 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01e3b1592052325a : q11EdgeS005G020082P00AtanSeries.lo = N3.frac (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84c44daf4b4651fd : q11EdgeS005G020082P00AtanSeries.hi = N3.frac (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanSeries_exact : atser q11EdgeS005G020082P00AtanRatio = q11EdgeS005G020082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P00AtanRatio q11EdgeS005G020082P00AtanDown q11EdgeS005G020082P00AtanUp q11EdgeS005G020082P00AtanH0 q11EdgeS005G020082P00AtanP6 q11EdgeS005G020082P00AtanSeries
    q11EdgeS005G020082P00AtanDown_exact q11EdgeS005G020082P00AtanUp_exact q11EdgeS005G020082P00AtanH0_exact q11EdgeS005G020082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P00AtanDown = N3.frac (-104094799723) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P00AtanUp = N3.frac (-52047399861) (549755813888) := by simp only [q11EdgeS005G020082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P00AtanH0 = N3.frac (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_550d657dd8ca50c2
  have hBridge7 : q11EdgeS005G020082P00AtanP6 = N3.frac (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a9d059b706ea76d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-104094799723 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-104094799723 : Int) * (8920906233003369262822087531530140088484822867879277805451870482771708866899966680128392574100148665787988751111151709505853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-928619947672148096197679351375405380248961134957023912900391415419856356430415295443338228926875412309726351025892230912880843331278719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanH0) = N3.frac (-928619947672148096197679351375405380248961134957023912900391415419856356430415295443338228926875412309726351025892230912880843331278719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082P00AtanDown) = N3.frac (104094799723) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-104094799723) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (104094799723 : Int) * (1618633063446336433285548185272779558075305064194441535808368155216373992583398075924210673027219692304093949553521199035525732143121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) = N3.frac (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) / (13 : Rat)) = N3.frac (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-928619947672148096197679351375405380248961134957023912900391415419856356430415295443338228926875412309726351025892230912880843331278719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanH0) - (((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) / (13 : Rat))) = N3.frac (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-928619947672148096197679351375405380248961134957023912900391415419856356430415295443338228926875412309726351025892230912880843331278719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (168491284564472343180937289216236086221377328009448049999804616024699428488234710088114258135627471997916344091749854483037871849451124067155483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14594224207550010183299419403629315194992905297051299720744992557305147548768490663132935451582993804881303045201206776858962404105816831475941112814850732942477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanH0) + (((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) / (13 : Rat))) = N3.frac (-14594224207550010183299419403629315194992905297051299720744992557305147548768490663132935451582993804881303045201206776858962404105816831475941112814850732942477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-52047399861 : Int) * 1099511627776 - (-104094799723 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082P00AtanUp - q11EdgeS005G020082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14594224207550010183299419403629315194992905297051299720744992557305147548768490663132935451582993804881303045201206776858962404105816831475941112814850732942477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanH0) + (((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P00AtanUp - q11EdgeS005G020082P00AtanDown)) = N3.frac (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082P00AtanSeries.lo = N3.frac (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01e3b1592052325a
  have hBridge53 : q11EdgeS005G020082P00AtanSeries.hi = N3.frac (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84c44daf4b4651fd
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanH0) - (((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) / (13 : Rat))) = q11EdgeS005G020082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082P00AtanDown * q11EdgeS005G020082P00AtanH0) + (((-q11EdgeS005G020082P00AtanDown) * q11EdgeS005G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P00AtanUp - q11EdgeS005G020082P00AtanDown)) = q11EdgeS005G020082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_20e2bc6b19f9af32 : q11EdgeS005G020082P00AtanShifted.lo = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8464de969e6be0d6 : q11EdgeS005G020082P00AtanShifted.hi = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanShifted_exact : atanS q11EdgeS005G020082P00AtanReduced = q11EdgeS005G020082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P00AtanReduced q11EdgeS005G020082P00AtanRatio q11EdgeS005G020082P00AtanIndex q11EdgeS005G020082P00AtanSeries q11EdgeS005G020082P00AtanShifted
    q11EdgeS005G020082P00AtanIndex_exact q11EdgeS005G020082P00AtanRatio_exact q11EdgeS005G020082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P00AtanSeries.lo = N3.frac (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01e3b1592052325a
  have hBridge9 : q11EdgeS005G020082P00AtanSeries.hi = N3.frac (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84c44daf4b4651fd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14594224207551177827901451196967559090407173813128813865628098032291646194757541830172358918123904436690182943582152337123518230597384283927857809104636120439667 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G020082P00AtanSeries.lo) = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14594224207409391019850435533566731147776872120808854117408648931814696823522165793157799109224674616468808049360312372746598642777491377411467572003228891964557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G020082P00AtanSeries.hi) = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P00AtanShifted.lo = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20e2bc6b19f9af32
  have hBridge21 : q11EdgeS005G020082P00AtanShifted.hi = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8464de969e6be0d6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G020082P00AtanSeries.lo) = q11EdgeS005G020082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G020082P00AtanSeries.hi) = q11EdgeS005G020082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_db0d34d704e511ac : q11EdgeS005G020082P00AtanPositive.lo = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a513f869d8c5a21 : q11EdgeS005G020082P00AtanPositive.hi = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P00AtanPositive_exact : atanP q11EdgeS005G020082P00AtanMagnitude = q11EdgeS005G020082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P00AtanMagnitude q11EdgeS005G020082P00AtanReduced q11EdgeS005G020082P00AtanShifted q11EdgeS005G020082P00AtanPositive
    q11EdgeS005G020082P00AtanReduced_exact q11EdgeS005G020082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P00AtanMagnitude = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1116196226296026987117 : Int) * 1 ≤ (1 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P00AtanShifted.lo = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20e2bc6b19f9af32
  have hBridge10 : q11EdgeS005G020082P00AtanShifted.hi = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8464de969e6be0d6
  have hBridge11 : q11EdgeS005G020082P00AtanPositive.lo = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db0d34d704e511ac
  have hBridge12 : q11EdgeS005G020082P00AtanPositive.hi = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a513f869d8c5a21
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P00AtanShifted.lo = q11EdgeS005G020082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P00AtanShifted.hi = q11EdgeS005G020082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P00AtanValue_exact : atanI q11EdgeS005G020082P00AtanArgument = q11EdgeS005G020082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P00AtanArgument q11EdgeS005G020082P00AtanMagnitude q11EdgeS005G020082P00AtanPositive q11EdgeS005G020082P00AtanValue
    q11EdgeS005G020082P00AtanMagnitude_exact q11EdgeS005G020082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P00AtanArgument = N3.frac (1116196226296026987117) (7356221032550000000000) := by simp only [q11EdgeS005G020082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7356221032550000000000 ≤ (1116196226296026987117 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P00AtanPositive.lo = N3.frac (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db0d34d704e511ac
  have hBridge10 : q11EdgeS005G020082P00AtanPositive.hi = N3.frac (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a513f869d8c5a21
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (165571431195 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5375648290431748946671275973806054470634088279172652278188628215981010722118499939735943652057937622898040869382308713677267877002308134470845496621818624516075137647062810624 rfl
  have hInt13 : (2220393766950908461744130531685633832652178777610461729938049061810201678553990314325893655887222295855288050211537025434088249138369528619029377364240824415208124323286097149 : Int) * 1099511627776 < ((165571431195 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9369339702836422106803137015553865910525775817228333066038857751608023963786356592735746478824097652988128199270285626183751255108632618537872855904525567483924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G020082P00AtanPositive.lo) = N3.frac (165571431195) 1099511627776 := root129_rdn_cert (165571431195 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((165571431197 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5498084733478329419847244031789369954678043930913054003158482195726307937999585836311681696984132488255840235029907732717362974556394922461804261365790939127606546583789764607 rfl
  have hInt17 : (2220393766964430305497968162339149768286950259488225583553938688653835765487274086177773977542054872329404909002453009092485151238600905435461605171367295428815854912616129283 : Int) * 1099511627776 ≤ (165571431197 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9246903259789841633627168957570550426481820165487931341069003771862726747905270696160008433897902787630328833622686607143656157554545830546914091160553252872393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G020082P00AtanPositive.hi) = N3.frac (165571431197) 1099511627776 := root129_rup_cert (165571431197 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082P00AtanValue.lo = N3.frac (165571431195) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082P00AtanValue.hi = N3.frac (165571431197) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (165571431195 : Int) * 1099511627776 = (165571431195 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082P00AtanPositive.lo) = q11EdgeS005G020082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (165571431197 : Int) * 1099511627776 = (165571431197 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082P00AtanPositive.hi) = q11EdgeS005G020082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082P00 : EV := ⟨⟨((-303500431 : Rat) / 34359738368), ((-9712013789 : Rat) / 1099511627776)⟩, ⟨((-15012391737 : Rat) / 274877906944), ((-60049566947 : Rat) / 1099511627776)⟩, ⟨((165571431195 : Rat) / 1099511627776), ((165571431197 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082P00AtU_exact : edge q11EdgeS005G020082P00U q11EdgeS005G020082Y = q11EdgeS005G020082P00 := by
  refine q11Edge082_exact q11EdgeS005G020082P00U q11EdgeS005G020082Y q11EdgeS005G020082P00LogArgument q11EdgeS005G020082P00AtanArgument q11EdgeS005G020082P00LogValue q11EdgeS005G020082P00AtanValue q11EdgeS005G020082P00
    q11EdgeS005G020082P00LogArgument_exact q11EdgeS005G020082P00AtanArgument_exact q11EdgeS005G020082P00LogValue_exact q11EdgeS005G020082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P00U = N3.frac (3348588678888080961351) (23574241182188703245000) := by simp only [q11EdgeS005G020082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (3348588678888080961351 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P00LogValue.lo = N3.frac (-15012391737) (137438953472) := by simp only [q11EdgeS005G020082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P00LogValue.hi = N3.frac (-60049566947) (549755813888) := by simp only [q11EdgeS005G020082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-15012391737 : Int) * (274877906944 : Int) = (-15012391737 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) = N3.frac (-15012391737) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-60049566947 : Int) * (1099511627776 : Int) = (-60049566947 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) = N3.frac (-60049566947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P00AtanValue.lo = N3.frac (165571431195) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P00AtanValue.hi = N3.frac (165571431197) (1099511627776) := by simp only [q11EdgeS005G020082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-15012391737 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-289890298681 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) - (1 : Rat)) = N3.frac (-289890298681) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3348588678888080961351 : Int) * (-289890298681 : Int) * (6480038073953078920827140833280000 : Int) = (-970723372282680988856951007278031 : Int) * 23574241182188703245000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) - (1 : Rat))) = N3.frac (-970723372282680988856951007278031) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (165571431195 : Int) * (40500237962206743255169630208 : Int) = (5709281458809675845612109375 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.lo) = N3.frac (5709281458809675845612109375) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-970723372282680988856951007278031 : Int) * 40500237962206743255169630208 + (5709281458809675845612109375 : Int) * 6480038073953078920827140833280000) * (6480038073953078920827140833280000 : Int) = (-57238338873132853559013507278031 : Int) * 6480038073953078920827140833280000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.lo)) = N3.frac (-57238338873132853559013507278031) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-60049566947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1159561194723 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1159561194723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3348588678888080961351 : Int) * (-1159561194723 : Int) * (25920152295812315683308563333120000 : Int) = (-3882893489127375366748915948150773 : Int) * 23574241182188703245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) - (1 : Rat))) = N3.frac (-3882893489127375366748915948150773) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (165571431197 : Int) * (40500237962206743255169630208 : Int) = (5709281458878640417792265625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.hi) = N3.frac (5709281458878640417792265625) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3882893489127375366748915948150773 : Int) * 40500237962206743255169630208 + (5709281458878640417792265625 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (-228953355445045499361865948150773 : Int) * 25920152295812315683308563333120000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.hi)) = N3.frac (-228953355445045499361865948150773) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6480038073953078920827140833280000 : Nat) := by decide +kernel
  have hInt79 : (-9712013792 : Int) * 6480038073953078920827140833280000 ≤ (-57238338873132853559013507278031 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-57238338873132853559013507278031 : Int) * 1099511627776 < ((-9712013792 : Int)+1) * 6480038073953078920827140833280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.lo))) = N3.frac (-9712013792) 1099511627776 := root129_rdn_cert (-9712013792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt83 : ((-9712013789 : Int)-1) * 25920152295812315683308563333120000 < (-228953355445045499361865948150773 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-228953355445045499361865948150773 : Int) * 1099511627776 ≤ (-9712013789 : Int) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.hi))) = N3.frac (-9712013789) 1099511627776 := root129_rup_cert (-9712013789 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P00.g.lo = N3.frac (-303500431) (34359738368) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-9712013792 : Int) * 34359738368 = (-303500431 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.lo))) = q11EdgeS005G020082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P00.g.hi = N3.frac (-9712013789) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-9712013789 : Int) * 1099511627776 = (-9712013789 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P00AtanValue.hi))) = q11EdgeS005G020082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P00.l.lo = N3.frac (-15012391737) (274877906944) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-15012391737 : Int) * 274877906944 = (-15012391737 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.lo) = q11EdgeS005G020082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P00.l.hi = N3.frac (-60049566947) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-60049566947 : Int) * 1099511627776 = (-60049566947 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P00LogValue.hi) = q11EdgeS005G020082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P00.a.lo = N3.frac (165571431195) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (165571431195 : Int) * 1099511627776 = (165571431195 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P00AtanValue.lo = q11EdgeS005G020082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P00.a.hi = N3.frac (165571431197) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (165571431197 : Int) * 1099511627776 = (165571431197 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P00AtanValue.hi = q11EdgeS005G020082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P00_exact : edge (q11EdgeS005G020082X - pinnedEdge 0) q11EdgeS005G020082Y = q11EdgeS005G020082P00 := by
  rw [q11EdgeS005G020082P00U_exact]
  exact q11EdgeS005G020082P00AtU_exact

end Li2Lean.P0.Q11Data
end
