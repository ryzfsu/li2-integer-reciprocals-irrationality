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

def q11EdgeS005G020082P02U : Rat := ((-2544971616659094849899 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082P02LogArgument : Rat := ((493502771447179300262446376954731385340310201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082P02AtanArgument : Rat := ((-2544971616659094849899 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082P02U_exact : q11EdgeS005G020082X - pinnedEdge 2 = q11EdgeS005G020082P02U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (16 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (-2544971616659094849899 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 2) = N3.frac (-2544971616659094849899) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P02U = N3.frac (-2544971616659094849899) (23574241182188703245000) := by simp only [q11EdgeS005G020082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2544971616659094849899 : Int) * 23574241182188703245000 = (-2544971616659094849899 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 2) = q11EdgeS005G020082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P02LogArgument_exact : q11EdgeS005G020082P02U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P02LogArgument := by
  have hBridge1 : q11EdgeS005G020082P02U = N3.frac (-2544971616659094849899) (23574241182188703245000) := by simp only [q11EdgeS005G020082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2544971616659094849899 : Int) * (-2544971616659094849899 : Int) * (555744847316001828742947680094673530025000000 : Int) = (6476880529600406826923876954731385340310201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02U * q11EdgeS005G020082P02U) = N3.frac (6476880529600406826923876954731385340310201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02U ^ 2) = (q11EdgeS005G020082P02U * q11EdgeS005G020082P02U) := pow_two q11EdgeS005G020082P02U
  have hBridge8 : (q11EdgeS005G020082P02U ^ 2) = N3.frac (6476880529600406826923876954731385340310201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6476880529600406826923876954731385340310201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (493502771447179300262446376954731385340310201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P02U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P02LogArgument = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (493502771447179300262446376954731385340310201 : Int) * 555744847316001828742947680094673530025000000 = (493502771447179300262446376954731385340310201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P02U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P02AtanArgument_exact : q11EdgeS005G020082P02U / q11EdgeS005G020082Y = q11EdgeS005G020082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P02U = N3.frac (-2544971616659094849899) (23574241182188703245000) := by simp only [q11EdgeS005G020082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2544971616659094849899 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (-2544971616659094849899 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02U / q11EdgeS005G020082Y) = N3.frac (-2544971616659094849899) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P02AtanArgument = N3.frac (-2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2544971616659094849899 : Int) * 22068663097650000000000 = (-2544971616659094849899 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P02U / q11EdgeS005G020082Y) = q11EdgeS005G020082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P02LogK : Int := 0
def q11EdgeS005G020082P02LogDown : Rat := ((976368990493 : Rat) / 1099511627776)
def q11EdgeS005G020082P02LogUp : Rat := ((488184495247 : Rat) / 549755813888)
def q11EdgeS005G020082P02LogY : Rat := ((-123142637283 : Rat) / 2075880618269)
theorem q11EdgeS005G020082P02LogK_exact : logRed q11EdgeS005G020082P02LogArgument = q11EdgeS005G020082P02LogK := by
  have hBridge1 : q11EdgeS005G020082P02LogArgument = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (42837732488278352050329035718242166275729801 : Int) * 493502771447179300262446376954731385340310201 + (-38040010280936579122095935526661785435016600 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P02LogArgument.num = (493502771447179300262446376954731385340310201 : Int) ∧ q11EdgeS005G020082P02LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (42837732488278352050329035718242166275729801) (-38040010280936579122095935526661785435016600) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 493502771447179300262446376954731385340310201 := by decide +kernel
  have hInt6 : (493502771447179300262446376954731385340310201 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 493502771447179300262446376954731385340310201 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (493502771447179300262446376954731385340310201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (493502771447179300262446376954731385340310201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P02LogArgument / pow2z (0 : Int)) = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (493502771447179300262446376954731385340310201 : Int) * 3 ≤ (4 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 555744847316001828742947680094673530025000000 ≤ (493502771447179300262446376954731385340310201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 493502771447179300262446376954731385340310201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P02LogDown_exact : rdn (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK) = q11EdgeS005G020082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogArgument = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (493502771447179300262446376954731385340310201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (493502771447179300262446376954731385340310201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK) = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : (976368990493 : Int) * 555744847316001828742947680094673530025000000 ≤ (493502771447179300262446376954731385340310201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (493502771447179300262446376954731385340310201 : Int) * 1099511627776 < ((976368990493 : Int)+1) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK)) = N3.frac (976368990493) 1099511627776 := root129_rdn_cert (976368990493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P02LogDown = N3.frac (976368990493) (1099511627776) := by simp only [q11EdgeS005G020082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (976368990493 : Int) * 1099511627776 = (976368990493 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK)) = q11EdgeS005G020082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P02LogUp_exact : rup (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK) = q11EdgeS005G020082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogArgument = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (493502771447179300262446376954731385340310201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (493502771447179300262446376954731385340310201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK) = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : ((976368990494 : Int)-1) * 555744847316001828742947680094673530025000000 < (493502771447179300262446376954731385340310201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (493502771447179300262446376954731385340310201 : Int) * 1099511627776 ≤ (976368990494 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK)) = N3.frac (976368990494) 1099511627776 := root129_rup_cert (976368990494 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P02LogUp = N3.frac (488184495247) (549755813888) := by simp only [q11EdgeS005G020082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (976368990494 : Int) * 549755813888 = (488184495247 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P02LogArgument / pow2z q11EdgeS005G020082P02LogK)) = q11EdgeS005G020082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P02LogY_exact : logCoordinate q11EdgeS005G020082P02LogDown = q11EdgeS005G020082P02LogY := by
  have hBridge1 : q11EdgeS005G020082P02LogDown = N3.frac (976368990493) (1099511627776) := by simp only [q11EdgeS005G020082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((976368990493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-123142637283 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P02LogDown - (1 : Rat)) = N3.frac (-123142637283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((976368990493 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2075880618269 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P02LogDown + (1 : Rat)) = N3.frac (2075880618269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-123142637283 : Int) * 1099511627776 * (2075880618269 : Int) = (-123142637283 : Int) * 1099511627776 * (2075880618269 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P02LogDown - (1 : Rat)) / (q11EdgeS005G020082P02LogDown + (1 : Rat))) = N3.frac (-123142637283) (2075880618269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P02LogDown = ((q11EdgeS005G020082P02LogDown - (1 : Rat)) / (q11EdgeS005G020082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P02LogDown = N3.frac (-123142637283) (2075880618269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-123142637283 : Int) * 2075880618269 = (-123142637283 : Int) * 2075880618269 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P02LogDown = q11EdgeS005G020082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P02LogH0 : Rat := ((572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892 : Rat) / 572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385)
def q11EdgeS005G020082P02LogH1 : Rat := ((133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489 : Rat) / 398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355)
def q11EdgeS005G020082P02LogH2 : Rat := ((6177292998608464223831746690295845619871788691804898611241748975517621468512 : Rat) / 30808813551102905158038461519075024470542330437600002723399881498449012444185)
def q11EdgeS005G020082P02LogH3 : Rat := ((204829552043514073531614915346384996960384548861415 : Rat) / 1429882073616669916161209906966340176705521816298717)
def q11EdgeS005G020082P02LogH4 : Rat := ((47538560736406855176718772 : Rat) / 426618753789183683959079739)
def q11EdgeS005G020082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P02LogP1 : Rat := ((15164109117012501622089 : Rat) / 4309280341304885696556361)
def q11EdgeS005G020082P02LogP2 : Rat := ((229950205312661671611994343261380856172723921 : Rat) / 18569897059956752157937790999562859437734049562321)
def q11EdgeS005G020082P02LogP3 : Rat := ((3486990004840629440594010363507541127817128064372258414370072290969 : Rat) / 80022892340527026384515484465129933689720338798961046034804887008958473881)
def q11EdgeS005G020082P02LogP4 : Rat := ((52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241 : Rat) / 344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041)
def q11EdgeS005G020082P02LogP5 : Rat := ((801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449 : Rat) / 1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801)
def q11EdgeS005G020082P02LogP6 : Rat := ((12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961 : Rat) / 6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161)
theorem q11EdgeS005G020082P02LogH6_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 6 0 = q11EdgeS005G020082P02LogH6 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P02LogH5_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 5 1 = q11EdgeS005G020082P02LogH5 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15164109117012501622089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4309280341304885696556361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH6)) = q11EdgeS005G020082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 5 0 q11EdgeS005G020082P02LogH6 q11EdgeS005G020082P02LogH5 q11EdgeS005G020082P02LogH6_exact hBridge32
theorem q11EdgeS005G020082P02LogH4_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 4 2 = q11EdgeS005G020082P02LogH4 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH4 = N3.frac (47538560736406855176718772) (426618753789183683959079739) := by simp only [q11EdgeS005G020082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47402083754353742662119971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15164109117012501622089 : Int) * (1 : Int) * (47402083754353742662119971 : Int) = (15164109117012501622089 : Int) * 4309280341304885696556361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH5) = N3.frac (15164109117012501622089) (47402083754353742662119971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47402083754353742662119971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (426618753789183683959079739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47402083754353742662119971 + (15164109117012501622089 : Int) * 9) * (426618753789183683959079739 : Int) = (47538560736406855176718772 : Int) * 9 * 47402083754353742662119971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH5)) = N3.frac (47538560736406855176718772) (426618753789183683959079739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426618753789183683959079739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (426618753789183683959079739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47538560736406855176718772 : Int) * 426618753789183683959079739 = (47538560736406855176718772 : Int) * 426618753789183683959079739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH5)) = q11EdgeS005G020082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 4 1 q11EdgeS005G020082P02LogH5 q11EdgeS005G020082P02LogH4 q11EdgeS005G020082P02LogH5_exact hBridge32
theorem q11EdgeS005G020082P02LogH3_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 3 3 = q11EdgeS005G020082P02LogH3 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH3 = N3.frac (204829552043514073531614915346384996960384548861415) (1429882073616669916161209906966340176705521816298717) := by simp only [q11EdgeS005G020082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P02LogH4 = N3.frac (47538560736406855176718772) (426618753789183683959079739) := by simp only [q11EdgeS005G020082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (426618753789183683959079739 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (204268867659524273737315700995191453815074545185531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15164109117012501622089 : Int) * (47538560736406855176718772 : Int) * (204268867659524273737315700995191453815074545185531 : Int) = (80097769141399970614173478741934735044286239412 : Int) * 4309280341304885696556361 * 426618753789183683959079739 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH4) = N3.frac (80097769141399970614173478741934735044286239412) (204268867659524273737315700995191453815074545185531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (204268867659524273737315700995191453815074545185531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1429882073616669916161209906966340176705521816298717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 204268867659524273737315700995191453815074545185531 + (80097769141399970614173478741934735044286239412 : Int) * 7) * (1429882073616669916161209906966340176705521816298717 : Int) = (204829552043514073531614915346384996960384548861415 : Int) * 7 * 204268867659524273737315700995191453815074545185531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH4)) = N3.frac (204829552043514073531614915346384996960384548861415) (1429882073616669916161209906966340176705521816298717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1429882073616669916161209906966340176705521816298717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1429882073616669916161209906966340176705521816298717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (204829552043514073531614915346384996960384548861415 : Int) * 1429882073616669916161209906966340176705521816298717 = (204829552043514073531614915346384996960384548861415 : Int) * 1429882073616669916161209906966340176705521816298717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH4)) = q11EdgeS005G020082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 3 2 q11EdgeS005G020082P02LogH4 q11EdgeS005G020082P02LogH3 q11EdgeS005G020082P02LogH4_exact hBridge32
theorem q11EdgeS005G020082P02LogH2_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 2 4 = q11EdgeS005G020082P02LogH2 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH2 = N3.frac (6177292998608464223831746690295845619871788691804898611241748975517621468512) (30808813551102905158038461519075024470542330437600002723399881498449012444185) := by simp only [q11EdgeS005G020082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P02LogH3 = N3.frac (204829552043514073531614915346384996960384548861415) (1429882073616669916161209906966340176705521816298717) := by simp only [q11EdgeS005G020082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1429882073616669916161209906966340176705521816298717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6161762710220581031607692303815004894108466087520000544679976299689802488837 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15164109117012501622089 : Int) * (204829552043514073531614915346384996960384548861415 : Int) * (6161762710220581031607692303815004894108466087520000544679976299689802488837 : Int) = (3106057677576638444810877296168145152664520856979613312354535165563795935 : Int) * 4309280341304885696556361 * 1429882073616669916161209906966340176705521816298717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH3) = N3.frac (3106057677576638444810877296168145152664520856979613312354535165563795935) (6161762710220581031607692303815004894108466087520000544679976299689802488837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6161762710220581031607692303815004894108466087520000544679976299689802488837 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30808813551102905158038461519075024470542330437600002723399881498449012444185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6161762710220581031607692303815004894108466087520000544679976299689802488837 + (3106057677576638444810877296168145152664520856979613312354535165563795935 : Int) * 5) * (30808813551102905158038461519075024470542330437600002723399881498449012444185 : Int) = (6177292998608464223831746690295845619871788691804898611241748975517621468512 : Int) * 5 * 6161762710220581031607692303815004894108466087520000544679976299689802488837 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH3)) = N3.frac (6177292998608464223831746690295845619871788691804898611241748975517621468512) (30808813551102905158038461519075024470542330437600002723399881498449012444185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30808813551102905158038461519075024470542330437600002723399881498449012444185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30808813551102905158038461519075024470542330437600002723399881498449012444185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6177292998608464223831746690295845619871788691804898611241748975517621468512 : Int) * 30808813551102905158038461519075024470542330437600002723399881498449012444185 = (6177292998608464223831746690295845619871788691804898611241748975517621468512 : Int) * 30808813551102905158038461519075024470542330437600002723399881498449012444185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH3)) = q11EdgeS005G020082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 2 3 q11EdgeS005G020082P02LogH3 q11EdgeS005G020082P02LogH2 q11EdgeS005G020082P02LogH3_exact hBridge32
theorem q11EdgeS005G020082P02LogH1_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 1 5 = q11EdgeS005G020082P02LogH1 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH1 = N3.frac (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489) (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355) := by simp only [q11EdgeS005G020082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P02LogH2 = N3.frac (6177292998608464223831746690295845619871788691804898611241748975517621468512) (30808813551102905158038461519075024470542330437600002723399881498449012444185) := by simp only [q11EdgeS005G020082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30808813551102905158038461519075024470542330437600002723399881498449012444185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132763814574695314645125703468870709206645840764208048559878632927515194788756411817001595890219210785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15164109117012501622089 : Int) * (6177292998608464223831746690295845619871788691804898611241748975517621468512 : Int) * (132763814574695314645125703468870709206645840764208048559878632927515194788756411817001595890219210785 : Int) = (93673145078656106832576947282952829196165162458042489266849052864428878777529071840663490237161568 : Int) * 4309280341304885696556361 * 30808813551102905158038461519075024470542330437600002723399881498449012444185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH2) = N3.frac (93673145078656106832576947282952829196165162458042489266849052864428878777529071840663490237161568) (132763814574695314645125703468870709206645840764208048559878632927515194788756411817001595890219210785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132763814574695314645125703468870709206645840764208048559878632927515194788756411817001595890219210785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 132763814574695314645125703468870709206645840764208048559878632927515194788756411817001595890219210785 + (93673145078656106832576947282952829196165162458042489266849052864428878777529071840663490237161568 : Int) * 3) * (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 : Int) = (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489 : Int) * 3 * 132763814574695314645125703468870709206645840764208048559878632927515194788756411817001595890219210785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH2)) = N3.frac (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489) (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489 : Int) * 398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 = (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489 : Int) * 398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH2)) = q11EdgeS005G020082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 1 4 q11EdgeS005G020082P02LogH2 q11EdgeS005G020082P02LogH1 q11EdgeS005G020082P02LogH2_exact hBridge32
theorem q11EdgeS005G020082P02LogH0_exact : hsum (q11EdgeS005G020082P02LogY ^ 2) 0 6 = q11EdgeS005G020082P02LogH0 := by
  have hBridge1 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge8 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P02LogH0 = N3.frac (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892) (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385) := by simp only [q11EdgeS005G020082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P02LogH1 = N3.frac (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489) (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355) := by simp only [q11EdgeS005G020082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15164109117012501622089 : Int) * (133044834009931282965623434310719567694234336251582176027679180086108481425088999032523586360930695489 : Int) * (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) = (672502126793804637599401004397509451552157499641343883984017910762622929514129048492976411427473969522186327840774471685507 : Int) * 4309280341304885696556361 * 398291443724085943935377110406612127619937522292624145679635898782545584366269235451004787670657632355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH1) = N3.frac (672502126793804637599401004397509451552157499641343883984017910762622929514129048492976411427473969522186327840774471685507) (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 + (672502126793804637599401004397509451552157499641343883984017910762622929514129048492976411427473969522186327840774471685507 : Int) * 1) * (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) = (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892 : Int) * 1 * 572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH1)) = N3.frac (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892) (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892 : Int) * 572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 = (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892 : Int) * 572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P02LogY ^ 2) * q11EdgeS005G020082P02LogH1)) = q11EdgeS005G020082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 0 5 q11EdgeS005G020082P02LogH1 q11EdgeS005G020082P02LogH0 q11EdgeS005G020082P02LogH1_exact hBridge32
theorem q11EdgeS005G020082P02LogP0_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P02LogP0 := by
  have hBridge1 : q11EdgeS005G020082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P02LogP1_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P02LogP1 := by
  have hBridge1 : q11EdgeS005G020082P02LogP1 = N3.frac (15164109117012501622089) (4309280341304885696556361) := by simp only [q11EdgeS005G020082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge10 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (15164109117012501622089 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 1 * 4309280341304885696556361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogP0 * (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15164109117012501622089 : Int) * 4309280341304885696556361 = (15164109117012501622089 : Int) * 4309280341304885696556361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P02LogP0 * (q11EdgeS005G020082P02LogY ^ 2)) = q11EdgeS005G020082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 0 q11EdgeS005G020082P02LogP0 q11EdgeS005G020082P02LogP1 q11EdgeS005G020082P02LogP0_exact hBridge19
theorem q11EdgeS005G020082P02LogP2_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P02LogP2 := by
  have hBridge1 : q11EdgeS005G020082P02LogP2 = N3.frac (229950205312661671611994343261380856172723921) (18569897059956752157937790999562859437734049562321) := by simp only [q11EdgeS005G020082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P02LogP1 = N3.frac (15164109117012501622089) (4309280341304885696556361) := by simp only [q11EdgeS005G020082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge10 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge9.trans hBridge8
  have hInt11 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18569897059956752157937790999562859437734049562321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15164109117012501622089 : Int) * (15164109117012501622089 : Int) * (18569897059956752157937790999562859437734049562321 : Int) = (229950205312661671611994343261380856172723921 : Int) * 4309280341304885696556361 * 4309280341304885696556361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogP1 * (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (229950205312661671611994343261380856172723921) (18569897059956752157937790999562859437734049562321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18569897059956752157937790999562859437734049562321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18569897059956752157937790999562859437734049562321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (229950205312661671611994343261380856172723921 : Int) * 18569897059956752157937790999562859437734049562321 = (229950205312661671611994343261380856172723921 : Int) * 18569897059956752157937790999562859437734049562321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P02LogP1 * (q11EdgeS005G020082P02LogY ^ 2)) = q11EdgeS005G020082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 1 q11EdgeS005G020082P02LogP1 q11EdgeS005G020082P02LogP2 q11EdgeS005G020082P02LogP1_exact hBridge19
theorem q11EdgeS005G020082P02LogP3_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P02LogP3 := by
  have hBridge1 : q11EdgeS005G020082P02LogP3 = N3.frac (3486990004840629440594010363507541127817128064372258414370072290969) (80022892340527026384515484465129933689720338798961046034804887008958473881) := by simp only [q11EdgeS005G020082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P02LogP2 = N3.frac (229950205312661671611994343261380856172723921) (18569897059956752157937790999562859437734049562321) := by simp only [q11EdgeS005G020082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge10 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge9.trans hBridge8
  have hInt11 : (18569897059956752157937790999562859437734049562321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80022892340527026384515484465129933689720338798961046034804887008958473881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (229950205312661671611994343261380856172723921 : Int) * (15164109117012501622089 : Int) * (80022892340527026384515484465129933689720338798961046034804887008958473881 : Int) = (3486990004840629440594010363507541127817128064372258414370072290969 : Int) * 18569897059956752157937790999562859437734049562321 * 4309280341304885696556361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogP2 * (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (3486990004840629440594010363507541127817128064372258414370072290969) (80022892340527026384515484465129933689720338798961046034804887008958473881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80022892340527026384515484465129933689720338798961046034804887008958473881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (80022892340527026384515484465129933689720338798961046034804887008958473881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3486990004840629440594010363507541127817128064372258414370072290969 : Int) * 80022892340527026384515484465129933689720338798961046034804887008958473881 = (3486990004840629440594010363507541127817128064372258414370072290969 : Int) * 80022892340527026384515484465129933689720338798961046034804887008958473881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P02LogP2 * (q11EdgeS005G020082P02LogY ^ 2)) = q11EdgeS005G020082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 2 q11EdgeS005G020082P02LogP2 q11EdgeS005G020082P02LogP3 q11EdgeS005G020082P02LogP2_exact hBridge19
theorem q11EdgeS005G020082P02LogP4_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P02LogP4 := by
  have hBridge1 : q11EdgeS005G020082P02LogP4 = N3.frac (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241) (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041) := by simp only [q11EdgeS005G020082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P02LogP3 = N3.frac (3486990004840629440594010363507541127817128064372258414370072290969) (80022892340527026384515484465129933689720338798961046034804887008958473881) := by simp only [q11EdgeS005G020082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge10 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge9.trans hBridge8
  have hInt11 : (80022892340527026384515484465129933689720338798961046034804887008958473881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3486990004840629440594010363507541127817128064372258414370072290969 : Int) * (15164109117012501622089 : Int) * (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 : Int) = (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241 : Int) * 80022892340527026384515484465129933689720338798961046034804887008958473881 * 4309280341304885696556361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogP3 * (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241) (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241 : Int) * 344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 = (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241 : Int) * 344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P02LogP3 * (q11EdgeS005G020082P02LogY ^ 2)) = q11EdgeS005G020082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 3 q11EdgeS005G020082P02LogP3 q11EdgeS005G020082P02LogP4 q11EdgeS005G020082P02LogP3_exact hBridge19
theorem q11EdgeS005G020082P02LogP5_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P02LogP5 := by
  have hBridge1 : q11EdgeS005G020082P02LogP5 = N3.frac (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449) (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801) := by simp only [q11EdgeS005G020082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P02LogP4 = N3.frac (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241) (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041) := by simp only [q11EdgeS005G020082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge10 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge9.trans hBridge8
  have hInt11 : (344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52877096923335256063398880278796382307825694785385521283791275079143994675146304885614241 : Int) * (15164109117012501622089 : Int) * (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 : Int) = (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449 : Int) * 344841076817390427649677151867196647289989196790150775480204241370169337113653017706497651662907041 * 4309280341304885696556361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogP4 * (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449) (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449 : Int) * 1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 = (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449 : Int) * 1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P02LogP4 * (q11EdgeS005G020082P02LogY ^ 2)) = q11EdgeS005G020082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 4 q11EdgeS005G020082P02LogP4 q11EdgeS005G020082P02LogP5 q11EdgeS005G020082P02LogP4_exact hBridge19
theorem q11EdgeS005G020082P02LogP6_exact : (q11EdgeS005G020082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P02LogP6 := by
  have hBridge1 : q11EdgeS005G020082P02LogP6 = N3.frac (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961) (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161) := by simp only [q11EdgeS005G020082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P02LogP5 = N3.frac (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449) (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801) := by simp only [q11EdgeS005G020082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge10 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge9.trans hBridge8
  have hInt11 : (1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (801834067536301856001415452420042381366828386073316744162827566499964570851380437011847061517599920613618569449 : Int) * (15164109117012501622089 : Int) * (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 : Int) = (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961 : Int) * 1486016873203588528699052257315091573287791351098037303181500736643876508214104615814638752245466237525596691555412160237801 * 4309280341304885696556361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P02LogP5 * (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961) (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961 : Int) * 6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 = (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961 : Int) * 6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P02LogP5 * (q11EdgeS005G020082P02LogY ^ 2)) = q11EdgeS005G020082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02LogY ^ 2) 5 q11EdgeS005G020082P02LogP5 q11EdgeS005G020082P02LogP6 q11EdgeS005G020082P02LogP5_exact hBridge19
def q11EdgeS005G020082P02LogPositive : QI := ⟨((-4081277433 : Rat) / 34359738368), ((-65300438927 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082P02LogPositive_exact : logPos q11EdgeS005G020082P02LogArgument q11EdgeS005G020082P02LogK = q11EdgeS005G020082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P02LogArgument q11EdgeS005G020082P02LogK q11EdgeS005G020082P02LogDown q11EdgeS005G020082P02LogUp q11EdgeS005G020082P02LogY q11EdgeS005G020082P02LogH0 q11EdgeS005G020082P02LogP6 q11EdgeS005G020082P02LogPositive
    q11EdgeS005G020082P02LogDown_exact q11EdgeS005G020082P02LogUp_exact q11EdgeS005G020082P02LogY_exact q11EdgeS005G020082P02LogH0_exact q11EdgeS005G020082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02LogDown = N3.frac (976368990493) (1099511627776) := by simp only [q11EdgeS005G020082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P02LogUp = N3.frac (488184495247) (549755813888) := by simp only [q11EdgeS005G020082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P02LogY = N3.frac (-123142637283) (2075880618269) := by simp only [q11EdgeS005G020082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P02LogH0 = N3.frac (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892) (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385) := by simp only [q11EdgeS005G020082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P02LogP6 = N3.frac (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961) (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161) := by simp only [q11EdgeS005G020082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (976368990493 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2075880618269 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-123142637283 : Int) * 1 < (0 : Int) * 2075880618269 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082P02LogY) = N3.frac (123142637283) (2075880618269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-123142637283) (2075880618269))
  have hInt18 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-123142637283 : Int) * (572788998310175388186734520070707765167351827672385705608861801518655078591944406137128896025931975416876912576674456163238892 : Int) * (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) = (-70534747858602827755592772077282249839094747908707715101066087494885680901033668370645302802339561410792146362086323481681010716034810436 : Int) * 2075880618269 * 572116496183381583549135119066310255715799670172744361724877783607892455662430277088635919614504501447354726248833681691553385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0) = N3.frac (-70534747858602827755592772077282249839094747908707715101066087494885680901033668370645302802339561410792146362086323481681010716034810436) (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-70534747858602827755592772077282249839094747908707715101066087494885680901033668370645302802339561410792146362086323481681010716034810436 : Int) * (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) = (-141069495717205655511185544154564499678189495817415430202132174989771361802067336741290605604679122821584292724172646963362021432069620872 : Int) * 1 * 1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) = N3.frac (-141069495717205655511185544154564499678189495817415430202132174989771361802067336741290605604679122821584292724172646963362021432069620872) (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13293240527367148757512223502678411254554324512240438863740507318399304931599053067350538163188937570119363367313068692391478349578683513565342914381958040879309 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (123142637283 : Int) * (12159099293858452929545509776039803381446353580969989974351496430243356095942464610423467285776186592514407752371886426875044198958961 : Int) * (13293240527367148757512223502678411254554324512240438863740507318399304931599053067350538163188937570119363367313068692391478349578683513565342914381958040879309 : Int) = (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * 2075880618269 * 6403663298543579026857121869642045798811256203154265851472972230599185353330309964532211255864123464874469074724911040761245394321567148276559202161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) = N3.frac (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963) (13293240527367148757512223502678411254554324512240438863740507318399304931599053067350538163188937570119363367313068692391478349578683513565342914381958040879309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2075880618269 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-123142637283 : Int) * (-123142637283 : Int) * (4309280341304885696556361 : Int) = (15164109117012501622089 : Int) * 2075880618269 * 2075880618269 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) = N3.frac (15164109117012501622089) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082P02LogY ^ 2) = (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogY) := pow_two q11EdgeS005G020082P02LogY
  have hBridge39 : (q11EdgeS005G020082P02LogY ^ 2) = N3.frac (15164109117012501622089) (4309280341304885696556361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4309280341304885696556361 - (15164109117012501622089 : Int) * 1) * (4309280341304885696556361 : Int) = (4294116232187873194934272 : Int) * 1 * 4309280341304885696556361 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2)) = N3.frac (4294116232187873194934272) (4309280341304885696556361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13293240527367148757512223502678411254554324512240438863740507318399304931599053067350538163188937570119363367313068692391478349578683513565342914381958040879309 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4309280341304885696556361 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13246462380226541024288185962976480183215867446044780099417663175866000922711883630118349085443751876048660338374126809138227163990203247565574390747150384365568 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4294116232187873194934272 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * 4309280341304885696556361 * (13246462380226541024288185962976480183215867446044780099417663175866000922711883630118349085443751876048660338374126809138227163990203247565574390747150384365568 : Int) = (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * 13293240527367148757512223502678411254554324512240438863740507318399304931599053067350538163188937570119363367313068692391478349578683513565342914381958040879309 * (4294116232187873194934272 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))) = N3.frac (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963) (13246462380226541024288185962976480183215867446044780099417663175866000922711883630118349085443751876048660338374126809138227163990203247565574390747150384365568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13246462380226541024288185962976480183215867446044780099417663175866000922711883630118349085443751876048660338374126809138227163990203247565574390747150384365568 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * (6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 : Int) = (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * 1 * 13246462380226541024288185962976480183215867446044780099417663175866000922711883630118349085443751876048660338374126809138227163990203247565574390747150384365568 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2)))) = N3.frac (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963) (6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G020082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G020082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((488184495247 : Int) * 1099511627776 - (976368990493 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082P02LogUp - q11EdgeS005G020082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (976368990493 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (976368990493 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (976368990493 : Int) = (1 : Int) * 1099511627776 * (976368990493 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P02LogUp - q11EdgeS005G020082P02LogDown) / q11EdgeS005G020082P02LogDown) = N3.frac (1) (976368990493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-141069495717205655511185544154564499678189495817415430202132174989771361802067336741290605604679122821584292724172646963362021432069620872 : Int) * 6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 - (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * 1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565) * (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) = (-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347 : Int) * 1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 * 6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) = N3.frac (-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347) (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347 : Int) * 1 + (0 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) * (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) = (-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogK : Rat) * L2.lo)) = N3.frac (-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347) (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-141069495717205655511185544154564499678189495817415430202132174989771361802067336741290605604679122821584292724172646963362021432069620872 : Int) * 6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 + (1497303554031592898646551464392200071972085210944355646719712798057726911143249867558440933003553450680929436801894493191144470956996620625542963 : Int) * 1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565) * (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) = (-302884405712904655478601762774895735103568555654665502786217660406240325317724655935796024971982824524636381718028172215600252294730869163896046803788186165621837 : Int) * 1187645545819052140461126890307593063643889710469942843649923072714414184328586433557862518123198988604618334479988106290013386608819790565 * 6623231190113270512144092981488240091607933723022390049708831587933000461355941815059174542721875938024330169187063404569113581995101623782787195373575192182784 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) = N3.frac (-302884405712904655478601762774895735103568555654665502786217660406240325317724655935796024971982824524636381718028172215600252294730869163896046803788186165621837) (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (976368990493 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-302884405712904655478601762774895735103568555654665502786217660406240325317724655935796024971982824524636381718028172215600252294730869163896046803788186165621837 : Int) * 976368990493 + (1 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) * (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) = (-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 * 976368990493 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogUp - q11EdgeS005G020082P02LogDown) / q11EdgeS005G020082P02LogDown)) = N3.frac (-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957) (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957 : Int) * 1 + (0 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) * (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Int) = (-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogUp - q11EdgeS005G020082P02LogDown) / q11EdgeS005G020082P02LogDown)) + ((q11EdgeS005G020082P02LogK : Rat) * L2.hi)) = N3.frac (-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957) (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Nat) := by decide +kernel
  have hInt114 : (-130600877856 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 ≤ (-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-302884405712905808402338367101427692948196137648720921291830087560088299496579160385517605274380844524154794454185196531266589753490626345138683691186067833703347 : Int) * 1099511627776 < ((-130600877856 : Int)+1) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogK : Rat) * L2.lo))) = N3.frac (-130600877856) 1099511627776 := root129_rdn_cert (-130600877856 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 : Nat) := by decide +kernel
  have hInt118 : ((-130600877854 : Int)-1) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 < (-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-302884405710292995303992918754672073866741782361186102903107611994353906952169845634617250213562192747866668077090130655969640796242764517809859106823453052154957 : Int) * 1099511627776 ≤ (-130600877854 : Int) * 2549944008193609147175475797872972435269054483363620169137900161354205177622037598797782198947922236139367115137019410759108729068114125156373070218826448990371840 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogUp - q11EdgeS005G020082P02LogDown) / q11EdgeS005G020082P02LogDown)) + ((q11EdgeS005G020082P02LogK : Rat) * L2.hi))) = N3.frac (-130600877854) 1099511627776 := root129_rup_cert (-130600877854 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082P02LogPositive.lo = N3.frac (-4081277433) (34359738368) := by simp only [q11EdgeS005G020082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082P02LogPositive.hi = N3.frac (-65300438927) (549755813888) := by simp only [q11EdgeS005G020082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-130600877856 : Int) * 34359738368 = (-4081277433 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogK : Rat) * L2.lo))) = q11EdgeS005G020082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-130600877854 : Int) * 549755813888 = (-65300438927 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082P02LogY * q11EdgeS005G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P02LogY) * q11EdgeS005G020082P02LogP6) / ((1 : Rat) - (q11EdgeS005G020082P02LogY ^ 2))))) + ((q11EdgeS005G020082P02LogUp - q11EdgeS005G020082P02LogDown) / q11EdgeS005G020082P02LogDown)) + ((q11EdgeS005G020082P02LogK : Rat) * L2.hi))) = q11EdgeS005G020082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082P02LogValue : QI := ⟨((-4081277433 : Rat) / 34359738368), ((-65300438927 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082P02LogValue_exact : logI q11EdgeS005G020082P02LogArgument = q11EdgeS005G020082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P02LogArgument q11EdgeS005G020082P02LogK q11EdgeS005G020082P02LogPositive q11EdgeS005G020082P02LogValue q11EdgeS005G020082P02LogK_exact q11EdgeS005G020082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02LogArgument = N3.frac (493502771447179300262446376954731385340310201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (493502771447179300262446376954731385340310201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P02LogPositive.lo = N3.frac (-4081277433) (34359738368) := by simp only [q11EdgeS005G020082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P02LogPositive.hi = N3.frac (-65300438927) (549755813888) := by simp only [q11EdgeS005G020082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P02LogValue.lo = N3.frac (-4081277433) (34359738368) := by simp only [q11EdgeS005G020082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P02LogValue.hi = N3.frac (-65300438927) (549755813888) := by simp only [q11EdgeS005G020082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-4081277433 : Int) * 34359738368 = (-4081277433 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P02LogPositive.lo = q11EdgeS005G020082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-65300438927 : Int) * 549755813888 = (-65300438927 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P02LogPositive.hi = q11EdgeS005G020082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P02AtanMagnitude : Rat := ((2544971616659094849899 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P02AtanReduced : Rat := ((2544971616659094849899 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P02AtanRatio : Rat := ((2544971616659094849899 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P02AtanDown : Rat := ((126796347947 : Rat) / 1099511627776)
def q11EdgeS005G020082P02AtanUp : Rat := ((31699086987 : Rat) / 274877906944)
def q11EdgeS005G020082P02AtanIndex : Nat := 0
theorem q11EdgeS005G020082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P02AtanArgument = q11EdgeS005G020082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P02AtanArgument = N3.frac (-2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2544971616659094849899 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P02AtanArgument) = N3.frac (2544971616659094849899) (22068663097650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2544971616659094849899) (22068663097650000000000))
  have hBridge8 : q11EdgeS005G020082P02AtanMagnitude = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2544971616659094849899 : Int) * 22068663097650000000000 = (2544971616659094849899 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P02AtanArgument) = q11EdgeS005G020082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P02AtanMagnitude = q11EdgeS005G020082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P02AtanMagnitude = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2544971616659094849899 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P02AtanReduced = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2544971616659094849899 : Int) * 22068663097650000000000 = (2544971616659094849899 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P02AtanMagnitude = q11EdgeS005G020082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P02AtanIndex_exact : atIdx q11EdgeS005G020082P02AtanReduced = q11EdgeS005G020082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P02AtanReduced = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (2544971616659094849899 : Int) * 8 < (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G020082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G020082P02AtanIndex]
theorem q11EdgeS005G020082P02AtanRatio_exact : (q11EdgeS005G020082P02AtanReduced - (q11EdgeS005G020082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P02AtanReduced * ((q11EdgeS005G020082P02AtanIndex : Rat) / 4)) = q11EdgeS005G020082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P02AtanReduced = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G020082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G020082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2544971616659094849899 : Int) * 1 - (0 : Int) * 22068663097650000000000) * (22068663097650000000000 : Int) = (2544971616659094849899 : Int) * 22068663097650000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P02AtanReduced - ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2544971616659094849899) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2544971616659094849899 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22068663097650000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P02AtanReduced * ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P02AtanReduced * ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2544971616659094849899 : Int) * 1 * (22068663097650000000000 : Int) = (2544971616659094849899 : Int) * 22068663097650000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P02AtanReduced - ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P02AtanReduced * ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2544971616659094849899) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P02AtanRatio = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2544971616659094849899 : Int) * 22068663097650000000000 = (2544971616659094849899 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P02AtanReduced - ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P02AtanReduced * ((q11EdgeS005G020082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P02AtanDown_exact : rdn q11EdgeS005G020082P02AtanRatio = q11EdgeS005G020082P02AtanDown := by
  have hBridge1 : q11EdgeS005G020082P02AtanRatio = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (22068663097650000000000 : Nat) := by decide +kernel
  have hInt3 : (126796347947 : Int) * 22068663097650000000000 ≤ (2544971616659094849899 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2544971616659094849899 : Int) * 1099511627776 < ((126796347947 : Int)+1) * 22068663097650000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P02AtanRatio) = N3.frac (126796347947) 1099511627776 := root129_rdn_cert (126796347947 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126796347947 : Int) * 1099511627776 = (126796347947 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P02AtanRatio) = q11EdgeS005G020082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P02AtanUp_exact : rup q11EdgeS005G020082P02AtanRatio = q11EdgeS005G020082P02AtanUp := by
  have hBridge1 : q11EdgeS005G020082P02AtanRatio = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (22068663097650000000000 : Nat) := by decide +kernel
  have hInt3 : ((126796347948 : Int)-1) * 22068663097650000000000 < (2544971616659094849899 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2544971616659094849899 : Int) * 1099511627776 ≤ (126796347948 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P02AtanRatio) = N3.frac (126796347948) 1099511627776 := root129_rup_cert (126796347948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P02AtanUp = N3.frac (31699086987) (274877906944) := by simp only [q11EdgeS005G020082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126796347948 : Int) * 274877906944 = (31699086987 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P02AtanRatio) = q11EdgeS005G020082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P02AtanH0 : Rat := ((8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G020082P02AtanH1 : Rat := ((2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G020082P02AtanH2 : Rat := ((1212912987720723988595864966379175844989738306224319453797391333488080337613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G020082P02AtanH3 : Rat := ((143208352790418510647889483585630865033342908713359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082P02AtanH4 : Rat := ((13153488191086650701734655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P02AtanP1 : Rat := ((16077313852696691114809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P02AtanP2 : Rat := ((258480020718112921325853494577989807219106481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P02AtanP3 : Rat := ((4155664417736644591122286101998579003409498381829993102372766977129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P02AtanP4 : Rat := ((66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P02AtanP5 : Rat := ((1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P02AtanP6 : Rat := ((17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P02AtanH6_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 6 0 = q11EdgeS005G020082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P02AtanH5_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 5 1 = q11EdgeS005G020082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-16077313852696691114809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH6)) = q11EdgeS005G020082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P02AtanDown ^ 2) 5 0 q11EdgeS005G020082P02AtanH6 q11EdgeS005G020082P02AtanH5 q11EdgeS005G020082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b1ef1a7ce8edd61 : q11EdgeS005G020082P02AtanH4 = N3.frac (13153488191086650701734655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanH4_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 4 2 = q11EdgeS005G020082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH4 = N3.frac (13153488191086650701734655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b1ef1a7ce8edd61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16077313852696691114809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16077313852696691114809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH5) = N3.frac (-16077313852696691114809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16077313852696691114809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13153488191086650701734655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH5)) = N3.frac (13153488191086650701734655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13153488191086650701734655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13153488191086650701734655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH5)) = q11EdgeS005G020082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P02AtanDown ^ 2) 4 1 q11EdgeS005G020082P02AtanH5 q11EdgeS005G020082P02AtanH4 q11EdgeS005G020082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_854bea65cc98bd28 : q11EdgeS005G020082P02AtanH3 = N3.frac (143208352790418510647889483585630865033342908713359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanH3_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 3 3 = q11EdgeS005G020082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH3 = N3.frac (143208352790418510647889483585630865033342908713359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_854bea65cc98bd28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P02AtanH4 = N3.frac (13153488191086650701734655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b1ef1a7ce8edd61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16077313852696691114809 : Int) * (13153488191086650701734655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-211472757905839750610759264754450558942059005895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH4) = N3.frac (-211472757905839750610759264754450558942059005895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-211472757905839750610759264754450558942059005895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143208352790418510647889483585630865033342908713359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH4)) = N3.frac (143208352790418510647889483585630865033342908713359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143208352790418510647889483585630865033342908713359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143208352790418510647889483585630865033342908713359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH4)) = q11EdgeS005G020082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P02AtanDown ^ 2) 3 2 q11EdgeS005G020082P02AtanH4 q11EdgeS005G020082P02AtanH3 q11EdgeS005G020082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87f8a89d1afe9a89 : q11EdgeS005G020082P02AtanH2 = N3.frac (1212912987720723988595864966379175844989738306224319453797391333488080337613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanH2_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 2 4 = q11EdgeS005G020082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH2 = N3.frac (1212912987720723988595864966379175844989738306224319453797391333488080337613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87f8a89d1afe9a89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P02AtanH3 = N3.frac (143208352790418510647889483585630865033342908713359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_854bea65cc98bd28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16077313852696691114809 : Int) * (143208352790418510647889483585630865033342908713359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2302405634139270361072040327133337295741606862096896836176352801541033431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH3) = N3.frac (-2302405634139270361072040327133337295741606862096896836176352801541033431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2302405634139270361072040327133337295741606862096896836176352801541033431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212912987720723988595864966379175844989738306224319453797391333488080337613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH3)) = N3.frac (1212912987720723988595864966379175844989738306224319453797391333488080337613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212912987720723988595864966379175844989738306224319453797391333488080337613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212912987720723988595864966379175844989738306224319453797391333488080337613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH3)) = q11EdgeS005G020082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P02AtanDown ^ 2) 2 3 q11EdgeS005G020082P02AtanH3 q11EdgeS005G020082P02AtanH2 q11EdgeS005G020082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85775129ca09c7b5 : q11EdgeS005G020082P02AtanH1 = N3.frac (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanH1_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 1 5 = q11EdgeS005G020082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH1 = N3.frac (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85775129ca09c7b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P02AtanH2 = N3.frac (1212912987720723988595864966379175844989738306224319453797391333488080337613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87f8a89d1afe9a89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16077313852696691114809 : Int) * (1212912987720723988595864966379175844989738306224319453797391333488080337613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19500382779598127390902455977456880262991659792163814331538466231246116025338167300200954064010917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH2) = N3.frac (-19500382779598127390902455977456880262991659792163814331538466231246116025338167300200954064010917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19500382779598127390902455977456880262991659792163814331538466231246116025338167300200954064010917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH2)) = N3.frac (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH2)) = q11EdgeS005G020082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P02AtanDown ^ 2) 1 4 q11EdgeS005G020082P02AtanH2 q11EdgeS005G020082P02AtanH1 q11EdgeS005G020082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f296d9d02f48c74a : q11EdgeS005G020082P02AtanH0 = N3.frac (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanH0_exact : hsum (-q11EdgeS005G020082P02AtanDown ^ 2) 0 6 = q11EdgeS005G020082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge8 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (-16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P02AtanH0 = N3.frac (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f296d9d02f48c74a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P02AtanH1 = N3.frac (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85775129ca09c7b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16077313852696691114809 : Int) * (2447564643709053017775347614648375812103132063529770134957294590803417667251301667976320256347734363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39350264951674199280674751464701083175994310260647839197345929920051370620714337605150954035186404337484807988119867481667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH1) = N3.frac (-39350264951674199280674751464701083175994310260647839197345929920051370620714337605150954035186404337484807988119867481667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39350264951674199280674751464701083175994310260647839197345929920051370620714337605150954035186404337484807988119867481667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH1)) = N3.frac (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P02AtanDown ^ 2)) * q11EdgeS005G020082P02AtanH1)) = q11EdgeS005G020082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P02AtanDown ^ 2) 0 5 q11EdgeS005G020082P02AtanH1 q11EdgeS005G020082P02AtanH0 q11EdgeS005G020082P02AtanH1_exact hBridge33
theorem q11EdgeS005G020082P02AtanP0_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db44fb4e0502dffa : q11EdgeS005G020082P02AtanP1 = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanP1_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP1 = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db44fb4e0502dffa
  have hBridge2 : q11EdgeS005G020082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge10 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16077313852696691114809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P02AtanP0 * (q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16077313852696691114809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16077313852696691114809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P02AtanP0 * (q11EdgeS005G020082P02AtanDown ^ 2)) = q11EdgeS005G020082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02AtanDown ^ 2) 0 q11EdgeS005G020082P02AtanP0 q11EdgeS005G020082P02AtanP1 q11EdgeS005G020082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9568c39fecc729c : q11EdgeS005G020082P02AtanP2 = N3.frac (258480020718112921325853494577989807219106481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanP2_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP2 = N3.frac (258480020718112921325853494577989807219106481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9568c39fecc729c
  have hBridge2 : q11EdgeS005G020082P02AtanP1 = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db44fb4e0502dffa
  have hBridge3 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge10 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16077313852696691114809 : Int) * (16077313852696691114809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (258480020718112921325853494577989807219106481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P02AtanP1 * (q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (258480020718112921325853494577989807219106481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258480020718112921325853494577989807219106481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (258480020718112921325853494577989807219106481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P02AtanP1 * (q11EdgeS005G020082P02AtanDown ^ 2)) = q11EdgeS005G020082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02AtanDown ^ 2) 1 q11EdgeS005G020082P02AtanP1 q11EdgeS005G020082P02AtanP2 q11EdgeS005G020082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c934c1408ae52849 : q11EdgeS005G020082P02AtanP3 = N3.frac (4155664417736644591122286101998579003409498381829993102372766977129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanP3_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP3 = N3.frac (4155664417736644591122286101998579003409498381829993102372766977129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c934c1408ae52849
  have hBridge2 : q11EdgeS005G020082P02AtanP2 = N3.frac (258480020718112921325853494577989807219106481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9568c39fecc729c
  have hBridge3 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge10 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258480020718112921325853494577989807219106481 : Int) * (16077313852696691114809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4155664417736644591122286101998579003409498381829993102372766977129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P02AtanP2 * (q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (4155664417736644591122286101998579003409498381829993102372766977129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4155664417736644591122286101998579003409498381829993102372766977129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4155664417736644591122286101998579003409498381829993102372766977129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P02AtanP2 * (q11EdgeS005G020082P02AtanDown ^ 2)) = q11EdgeS005G020082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02AtanDown ^ 2) 2 q11EdgeS005G020082P02AtanP2 q11EdgeS005G020082P02AtanP3 q11EdgeS005G020082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80817aba8c9925c2 : q11EdgeS005G020082P02AtanP4 = N3.frac (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanP4_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP4 = N3.frac (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80817aba8c9925c2
  have hBridge2 : q11EdgeS005G020082P02AtanP3 = N3.frac (4155664417736644591122286101998579003409498381829993102372766977129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c934c1408ae52849
  have hBridge3 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge10 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4155664417736644591122286101998579003409498381829993102372766977129 : Int) * (16077313852696691114809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P02AtanP3 * (q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P02AtanP3 * (q11EdgeS005G020082P02AtanDown ^ 2)) = q11EdgeS005G020082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02AtanDown ^ 2) 3 q11EdgeS005G020082P02AtanP3 q11EdgeS005G020082P02AtanP4 q11EdgeS005G020082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f00bbb388c25884d : q11EdgeS005G020082P02AtanP5 = N3.frac (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanP5_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP5 = N3.frac (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f00bbb388c25884d
  have hBridge2 : q11EdgeS005G020082P02AtanP4 = N3.frac (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80817aba8c9925c2
  have hBridge3 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge10 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66811921110436085048816243366328844584677920651386156853418760032969102379285984016203361 : Int) * (16077313852696691114809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P02AtanP4 * (q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P02AtanP4 * (q11EdgeS005G020082P02AtanDown ^ 2)) = q11EdgeS005G020082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02AtanDown ^ 2) 4 q11EdgeS005G020082P02AtanP4 q11EdgeS005G020082P02AtanP5 q11EdgeS005G020082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0653b3325b86aecd : q11EdgeS005G020082P02AtanP6 = N3.frac (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanP6_exact : (q11EdgeS005G020082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P02AtanP6 = N3.frac (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0653b3325b86aecd
  have hBridge2 : q11EdgeS005G020082P02AtanP5 = N3.frac (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f00bbb388c25884d
  have hBridge3 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126796347947 : Int) * (126796347947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16077313852696691114809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P02AtanDown ^ 2) = (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanDown) := pow_two q11EdgeS005G020082P02AtanDown
  have hBridge10 : (q11EdgeS005G020082P02AtanDown ^ 2) = N3.frac (16077313852696691114809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1074156224794092563716944162972883169205072614354479685719336429304076577900784406224033694807933846694742673049 : Int) * (16077313852696691114809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P02AtanP5 * (q11EdgeS005G020082P02AtanDown ^ 2)) = N3.frac (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P02AtanP5 * (q11EdgeS005G020082P02AtanDown ^ 2)) = q11EdgeS005G020082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P02AtanDown ^ 2) 5 q11EdgeS005G020082P02AtanP5 q11EdgeS005G020082P02AtanP6 q11EdgeS005G020082P02AtanP5_exact hBridge19
def q11EdgeS005G020082P02AtanSeries : QI := ⟨((17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Rat) / (45045 * 2 ^ 520)), ((17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G020082P02AtanShifted : QI := ⟨((17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Rat) / (45045 * 2 ^ 520)), ((17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G020082P02AtanPositive : QI := ⟨((17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Rat) / (45045 * 2 ^ 520)), ((17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G020082P02AtanValue : QI := ⟨((-126238709255 : Rat) / 1099511627776), ((-126238709253 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bcffa64e848a145d : q11EdgeS005G020082P02AtanSeries.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f6a4ccd32fcf75c : q11EdgeS005G020082P02AtanSeries.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanSeries_exact : atser q11EdgeS005G020082P02AtanRatio = q11EdgeS005G020082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P02AtanRatio q11EdgeS005G020082P02AtanDown q11EdgeS005G020082P02AtanUp q11EdgeS005G020082P02AtanH0 q11EdgeS005G020082P02AtanP6 q11EdgeS005G020082P02AtanSeries
    q11EdgeS005G020082P02AtanDown_exact q11EdgeS005G020082P02AtanUp_exact q11EdgeS005G020082P02AtanH0_exact q11EdgeS005G020082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02AtanDown = N3.frac (126796347947) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P02AtanUp = N3.frac (31699086987) (274877906944) := by simp only [q11EdgeS005G020082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P02AtanH0 = N3.frac (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f296d9d02f48c74a
  have hBridge7 : q11EdgeS005G020082P02AtanP6 = N3.frac (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0653b3325b86aecd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126796347947 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (126796347947 : Int) * (8908145562619464063877085179525735061376436261892611632760888740493292639667640401786570195080491181587919682897450197066173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1129520324320421642198021526263302063283224013009803601336089432992542121958992226821404834887165627532287024084555000306306190291696831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanH0) = N3.frac (1129520324320421642198021526263302063283224013009803601336089432992542121958992226821404834887165627532287024084555000306306190291696831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126796347947 : Int) * (17269546752842445320147442153167974770262757126217525307500512747245597539972620742957255157818120466009549499777878747553892409082641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) = N3.frac (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) / (13 : Rat)) = N3.frac (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1129520324320421642198021526263302063283224013009803601336089432992542121958992226821404834887165627532287024084555000306306190291696831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanH0) - ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) / (13 : Rat))) = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1129520324320421642198021526263302063283224013009803601336089432992542121958992226821404834887165627532287024084555000306306190291696831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2189715458960394708083736884595141397307553941191431134899113183180661651542295660577477774738766799949708624998555712888419917036244611313688027 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17751581690063404824681552634992402736182335749474240746658759611407516464413098753710154979051007106983803196834563647050854078771233723268386037486101568280883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanH0) + ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) / (13 : Rat))) = N3.frac (17751581690063404824681552634992402736182335749474240746658759611407516464413098753710154979051007106983803196834563647050854078771233723268386037486101568280883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((31699086987 : Int) * 1099511627776 - (126796347947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082P02AtanUp - q11EdgeS005G020082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17751581690063404824681552634992402736182335749474240746658759611407516464413098753710154979051007106983803196834563647050854078771233723268386037486101568280883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanH0) + ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P02AtanUp - q11EdgeS005G020082P02AtanDown)) = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082P02AtanSeries.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcffa64e848a145d
  have hBridge52 : q11EdgeS005G020082P02AtanSeries.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f6a4ccd32fcf75c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanH0) - ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) / (13 : Rat))) = q11EdgeS005G020082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanH0) + ((q11EdgeS005G020082P02AtanDown * q11EdgeS005G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P02AtanUp - q11EdgeS005G020082P02AtanDown)) = q11EdgeS005G020082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ff52b390120a1ad : q11EdgeS005G020082P02AtanShifted.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_039e6e9272f4a9c2 : q11EdgeS005G020082P02AtanShifted.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanShifted_exact : atanS q11EdgeS005G020082P02AtanReduced = q11EdgeS005G020082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P02AtanReduced q11EdgeS005G020082P02AtanRatio q11EdgeS005G020082P02AtanIndex q11EdgeS005G020082P02AtanSeries q11EdgeS005G020082P02AtanShifted
    q11EdgeS005G020082P02AtanIndex_exact q11EdgeS005G020082P02AtanRatio_exact q11EdgeS005G020082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02AtanSeries.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcffa64e848a145d
  have hBridge5 : q11EdgeS005G020082P02AtanSeries.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f6a4ccd32fcf75c
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G020082P02AtanSeries.lo) = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G020082P02AtanSeries.hi) = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G020082P02AtanShifted.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ff52b390120a1ad
  have hBridge17 : q11EdgeS005G020082P02AtanShifted.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039e6e9272f4a9c2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G020082P02AtanSeries.lo) = q11EdgeS005G020082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G020082P02AtanSeries.hi) = q11EdgeS005G020082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G020082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bcd9c44a2053ff48 : q11EdgeS005G020082P02AtanPositive.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0418c4f78aad7a88 : q11EdgeS005G020082P02AtanPositive.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P02AtanPositive_exact : atanP q11EdgeS005G020082P02AtanMagnitude = q11EdgeS005G020082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P02AtanMagnitude q11EdgeS005G020082P02AtanReduced q11EdgeS005G020082P02AtanShifted q11EdgeS005G020082P02AtanPositive
    q11EdgeS005G020082P02AtanReduced_exact q11EdgeS005G020082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02AtanMagnitude = N3.frac (2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2544971616659094849899 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P02AtanShifted.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ff52b390120a1ad
  have hBridge10 : q11EdgeS005G020082P02AtanShifted.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039e6e9272f4a9c2
  have hBridge11 : q11EdgeS005G020082P02AtanPositive.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd9c44a2053ff48
  have hBridge12 : q11EdgeS005G020082P02AtanPositive.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0418c4f78aad7a88
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P02AtanShifted.lo = q11EdgeS005G020082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P02AtanShifted.hi = q11EdgeS005G020082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P02AtanValue_exact : atanI q11EdgeS005G020082P02AtanArgument = q11EdgeS005G020082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P02AtanArgument q11EdgeS005G020082P02AtanMagnitude q11EdgeS005G020082P02AtanPositive q11EdgeS005G020082P02AtanValue
    q11EdgeS005G020082P02AtanMagnitude_exact q11EdgeS005G020082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02AtanArgument = N3.frac (-2544971616659094849899) (22068663097650000000000) := by simp only [q11EdgeS005G020082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2544971616659094849899 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P02AtanPositive.lo = N3.frac (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd9c44a2053ff48
  have hBridge10 : q11EdgeS005G020082P02AtanPositive.hi = N3.frac (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0418c4f78aad7a88
  have hBridge11 : (-q11EdgeS005G020082P02AtanPositive.hi) = N3.frac (-17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-126238709255 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124875724579059105143441225503904145087107119471165769973363833869397674764411639557621808555370030459758904087901585659888378634570889349765760530514292319977472 rfl
  have hInt14 : (-17751581690204023988130536505054986783398368925716686349995103236897967189659423623685291321409326295396298192675458051163217840099559177332859578297723409258803 : Int) * 1099511627776 < ((-126238709255 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29736680721232552162238635243406533648843737076311826109722969390108721583662068876308540951427579754717252085413041965252701340152728760502938021672346554728447 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P02AtanPositive.hi)) = N3.frac (-126238709255) 1099511627776 := root129_rdn_cert (-126238709255 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P02AtanPositive.lo) = N3.frac (-17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-126238709253 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141560514606988459699131424305624223274214086089797350317378435544012037756385391676148496752623692759827048936400432149550285486063990839962817860348412356984831 rfl
  have hInt19 : (-17751581690048230096550957099665382439572091419590899397846302993642665610053656768464966870123205186004863542910912166279614087680916973243324862329697710253773 : Int) * 1099511627776 ≤ (-126238709253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13051890693303197606548436441686455461736770457680245765708367715494358591688316757781852754173917454649107236914195475590794488659627270305880691838226517721088 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P02AtanPositive.lo)) = N3.frac (-126238709253) 1099511627776 := root129_rup_cert (-126238709253 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P02AtanValue.lo = N3.frac (-126238709255) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P02AtanValue.hi = N3.frac (-126238709253) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-126238709255 : Int) * 1099511627776 = (-126238709255 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P02AtanPositive.hi)) = q11EdgeS005G020082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-126238709253 : Int) * 1099511627776 = (-126238709253 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P02AtanPositive.lo)) = q11EdgeS005G020082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P02 : EV := ⟨⟨((473223355 : Rat) / 68719476736), ((7571573683 : Rat) / 1099511627776)⟩, ⟨((-4081277433 : Rat) / 68719476736), ((-65300438927 : Rat) / 1099511627776)⟩, ⟨((-126238709255 : Rat) / 1099511627776), ((-126238709253 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082P02AtU_exact : edge q11EdgeS005G020082P02U q11EdgeS005G020082Y = q11EdgeS005G020082P02 := by
  refine q11Edge082_exact q11EdgeS005G020082P02U q11EdgeS005G020082Y q11EdgeS005G020082P02LogArgument q11EdgeS005G020082P02AtanArgument q11EdgeS005G020082P02LogValue q11EdgeS005G020082P02AtanValue q11EdgeS005G020082P02
    q11EdgeS005G020082P02LogArgument_exact q11EdgeS005G020082P02AtanArgument_exact q11EdgeS005G020082P02LogValue_exact q11EdgeS005G020082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P02U = N3.frac (-2544971616659094849899) (23574241182188703245000) := by simp only [q11EdgeS005G020082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-2544971616659094849899 : Int) * 1 < (0 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P02LogValue.lo = N3.frac (-4081277433) (34359738368) := by simp only [q11EdgeS005G020082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P02LogValue.hi = N3.frac (-65300438927) (549755813888) := by simp only [q11EdgeS005G020082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-4081277433 : Int) * (68719476736 : Int) = (-4081277433 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) = N3.frac (-4081277433) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-65300438927 : Int) * (1099511627776 : Int) = (-65300438927 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) = N3.frac (-65300438927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P02AtanValue.lo = N3.frac (-126238709255) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P02AtanValue.hi = N3.frac (-126238709253) (1099511627776) := by simp only [q11EdgeS005G020082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-65300438927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1164812066703 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1164812066703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2544971616659094849899 : Int) * (-1164812066703 : Int) * (25920152295812315683308563333120000 : Int) = (2964413648501155336312157760812997 : Int) * 23574241182188703245000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) - (1 : Rat))) = N3.frac (2964413648501155336312157760812997) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-126238709255 : Int) * (40500237962206743255169630208 : Int) = (-4352999288173103162110546875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.lo) = N3.frac (-4352999288173103162110546875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2964413648501155336312157760812997 : Int) * 40500237962206743255169630208 + (-4352999288173103162110546875 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (178494104070369312561407760812997 : Int) * 25920152295812315683308563333120000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.lo)) = N3.frac (178494104070369312561407760812997) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-4081277433 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-72800754169 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) - (1 : Rat)) = N3.frac (-72800754169) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1620009518488269730206785208320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2544971616659094849899 : Int) * (-72800754169 : Int) * (1620009518488269730206785208320000 : Int) = (185275853031481269245551053478931 : Int) * 23574241182188703245000 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) - (1 : Rat))) = N3.frac (185275853031481269245551053478931) (1620009518488269730206785208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-126238709253 : Int) * (40500237962206743255169630208 : Int) = (-4352999288104138589930390625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.hi) = N3.frac (-4352999288104138589930390625) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1620009518488269730206785208320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1620009518488269730206785208320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((185275853031481269245551053478931 : Int) * 40500237962206743255169630208 + (-4352999288104138589930390625 : Int) * 1620009518488269730206785208320000) * (1620009518488269730206785208320000 : Int) = (11155881507315725648335428478931 : Int) * 1620009518488269730206785208320000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.hi)) = N3.frac (11155881507315725648335428478931) (1620009518488269730206785208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt79 : (7571573680 : Int) * 25920152295812315683308563333120000 ≤ (178494104070369312561407760812997 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (178494104070369312561407760812997 : Int) * 1099511627776 < ((7571573680 : Int)+1) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.lo))) = N3.frac (7571573680) 1099511627776 := root129_rdn_cert (7571573680 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1620009518488269730206785208320000 : Nat) := by decide +kernel
  have hInt83 : ((7571573683 : Int)-1) * 1620009518488269730206785208320000 < (11155881507315725648335428478931 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (11155881507315725648335428478931 : Int) * 1099511627776 ≤ (7571573683 : Int) * 1620009518488269730206785208320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.hi))) = N3.frac (7571573683) 1099511627776 := root129_rup_cert (7571573683 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P02.g.lo = N3.frac (473223355) (68719476736) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7571573680 : Int) * 68719476736 = (473223355 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.lo))) = q11EdgeS005G020082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P02.g.hi = N3.frac (7571573683) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7571573683 : Int) * 1099511627776 = (7571573683 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P02AtanValue.hi))) = q11EdgeS005G020082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P02.l.lo = N3.frac (-4081277433) (68719476736) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-4081277433 : Int) * 68719476736 = (-4081277433 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.lo) = q11EdgeS005G020082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P02.l.hi = N3.frac (-65300438927) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-65300438927 : Int) * 1099511627776 = (-65300438927 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P02LogValue.hi) = q11EdgeS005G020082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P02.a.lo = N3.frac (-126238709255) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-126238709255 : Int) * 1099511627776 = (-126238709255 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P02AtanValue.lo = q11EdgeS005G020082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P02.a.hi = N3.frac (-126238709253) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-126238709253 : Int) * 1099511627776 = (-126238709253 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P02AtanValue.hi = q11EdgeS005G020082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P02_exact : edge (q11EdgeS005G020082X - pinnedEdge 2) q11EdgeS005G020082Y = q11EdgeS005G020082P02 := by
  rw [q11EdgeS005G020082P02U_exact]
  exact q11EdgeS005G020082P02AtU_exact

end Li2Lean.P0.Q11Data
end
