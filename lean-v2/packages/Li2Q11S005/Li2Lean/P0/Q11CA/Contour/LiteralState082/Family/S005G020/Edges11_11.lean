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

def q11EdgeS005G020082F02U : Rat := ((68177751929907014885101 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082F02LogArgument : Rat := ((5135231749133518586141998008221452780231780201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082F02AtanArgument : Rat := ((68177751929907014885101 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082F02U_exact : q11EdgeS005G020082X + frequencyEdge 2 = q11EdgeS005G020082F02U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 2 + (5 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (68177751929907014885101 : Int) * 23574241182188703245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X + frequencyEdge 2) = N3.frac (68177751929907014885101) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082F02U = N3.frac (68177751929907014885101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68177751929907014885101 : Int) * 23574241182188703245000 = (68177751929907014885101 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X + frequencyEdge 2) = q11EdgeS005G020082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082F02LogArgument_exact : q11EdgeS005G020082F02U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082F02LogArgument := by
  have hBridge1 : q11EdgeS005G020082F02U = N3.frac (68177751929907014885101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68177751929907014885101 : Int) * (68177751929907014885101 : Int) * (555744847316001828742947680094673530025000000 : Int) = (4648205858215939692706475508221452780231780201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02U * q11EdgeS005G020082F02U) = N3.frac (4648205858215939692706475508221452780231780201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02U ^ 2) = (q11EdgeS005G020082F02U * q11EdgeS005G020082F02U) := pow_two q11EdgeS005G020082F02U
  have hBridge8 : (q11EdgeS005G020082F02U ^ 2) = N3.frac (4648205858215939692706475508221452780231780201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4648205858215939692706475508221452780231780201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (5135231749133518586141998008221452780231780201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082F02U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (5135231749133518586141998008221452780231780201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082F02LogArgument = N3.frac (5135231749133518586141998008221452780231780201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5135231749133518586141998008221452780231780201 : Int) * 555744847316001828742947680094673530025000000 = (5135231749133518586141998008221452780231780201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082F02U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082F02AtanArgument_exact : q11EdgeS005G020082F02U / q11EdgeS005G020082Y = q11EdgeS005G020082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G020082F02U = N3.frac (68177751929907014885101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68177751929907014885101 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (68177751929907014885101 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02U / q11EdgeS005G020082Y) = N3.frac (68177751929907014885101) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082F02AtanArgument = N3.frac (68177751929907014885101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68177751929907014885101 : Int) * 22068663097650000000000 = (68177751929907014885101 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F02U / q11EdgeS005G020082Y) = q11EdgeS005G020082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082F02LogK : Int := 3
def q11EdgeS005G020082F02LogDown : Rat := ((1269972867667 : Rat) / 1099511627776)
def q11EdgeS005G020082F02LogUp : Rat := ((317493216917 : Rat) / 274877906944)
def q11EdgeS005G020082F02LogY : Rat := ((170461239891 : Rat) / 2369484495443)
theorem q11EdgeS005G020082F02LogK_exact : logRed q11EdgeS005G020082F02LogArgument = q11EdgeS005G020082F02LogK := by
  have hBridge1 : q11EdgeS005G020082F02LogArgument = N3.frac (5135231749133518586141998008221452780231780201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-210946208778298320494329182813399058727740199 : Int) * 5135231749133518586141998008221452780231780201 + (1949199662235850869332999691895462720754101104 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082F02LogArgument.num = (5135231749133518586141998008221452780231780201 : Int) ∧ q11EdgeS005G020082F02LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-210946208778298320494329182813399058727740199) (1949199662235850869332999691895462720754101104) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 5135231749133518586141998008221452780231780201 := by decide +kernel
  have hInt6 : (5135231749133518586141998008221452780231780201 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5135231749133518586141998008221452780231780201 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4445958778528014629943581440757388240200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5135231749133518586141998008221452780231780201 : Int) * 1 * (4445958778528014629943581440757388240200000000 : Int) = (5135231749133518586141998008221452780231780201 : Int) * 555744847316001828742947680094673530025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F02LogArgument / pow2z (3 : Int)) = N3.frac (5135231749133518586141998008221452780231780201) (4445958778528014629943581440757388240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4445958778528014629943581440757388240200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (5135231749133518586141998008221452780231780201 : Int) * 3 ≤ (4 : Int) * 4445958778528014629943581440757388240200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4445958778528014629943581440757388240200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4445958778528014629943581440757388240200000000 ≤ (5135231749133518586141998008221452780231780201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 148 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5135231749133518586141998008221452780231780201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G020082F02LogDown_exact : rdn (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK) = q11EdgeS005G020082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogArgument = N3.frac (5135231749133518586141998008221452780231780201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4445958778528014629943581440757388240200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5135231749133518586141998008221452780231780201 : Int) * 1 * (4445958778528014629943581440757388240200000000 : Int) = (5135231749133518586141998008221452780231780201 : Int) * 555744847316001828742947680094673530025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK) = N3.frac (5135231749133518586141998008221452780231780201) (4445958778528014629943581440757388240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4445958778528014629943581440757388240200000000 : Nat) := by decide +kernel
  have hInt17 : (1269972867667 : Int) * 4445958778528014629943581440757388240200000000 ≤ (5135231749133518586141998008221452780231780201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5135231749133518586141998008221452780231780201 : Int) * 1099511627776 < ((1269972867667 : Int)+1) * 4445958778528014629943581440757388240200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK)) = N3.frac (1269972867667) 1099511627776 := root129_rdn_cert (1269972867667 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F02LogDown = N3.frac (1269972867667) (1099511627776) := by simp only [q11EdgeS005G020082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1269972867667 : Int) * 1099511627776 = (1269972867667 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK)) = q11EdgeS005G020082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F02LogUp_exact : rup (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK) = q11EdgeS005G020082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogArgument = N3.frac (5135231749133518586141998008221452780231780201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4445958778528014629943581440757388240200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5135231749133518586141998008221452780231780201 : Int) * 1 * (4445958778528014629943581440757388240200000000 : Int) = (5135231749133518586141998008221452780231780201 : Int) * 555744847316001828742947680094673530025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK) = N3.frac (5135231749133518586141998008221452780231780201) (4445958778528014629943581440757388240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4445958778528014629943581440757388240200000000 : Nat) := by decide +kernel
  have hInt17 : ((1269972867668 : Int)-1) * 4445958778528014629943581440757388240200000000 < (5135231749133518586141998008221452780231780201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5135231749133518586141998008221452780231780201 : Int) * 1099511627776 ≤ (1269972867668 : Int) * 4445958778528014629943581440757388240200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK)) = N3.frac (1269972867668) 1099511627776 := root129_rup_cert (1269972867668 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F02LogUp = N3.frac (317493216917) (274877906944) := by simp only [q11EdgeS005G020082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1269972867668 : Int) * 274877906944 = (317493216917 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082F02LogArgument / pow2z q11EdgeS005G020082F02LogK)) = q11EdgeS005G020082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F02LogY_exact : logCoordinate q11EdgeS005G020082F02LogDown = q11EdgeS005G020082F02LogY := by
  have hBridge1 : q11EdgeS005G020082F02LogDown = N3.frac (1269972867667) (1099511627776) := by simp only [q11EdgeS005G020082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1269972867667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (170461239891 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082F02LogDown - (1 : Rat)) = N3.frac (170461239891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1269972867667 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2369484495443 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F02LogDown + (1 : Rat)) = N3.frac (2369484495443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170461239891 : Int) * 1099511627776 * (2369484495443 : Int) = (170461239891 : Int) * 1099511627776 * (2369484495443 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082F02LogDown - (1 : Rat)) / (q11EdgeS005G020082F02LogDown + (1 : Rat))) = N3.frac (170461239891) (2369484495443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082F02LogDown = ((q11EdgeS005G020082F02LogDown - (1 : Rat)) / (q11EdgeS005G020082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082F02LogDown = N3.frac (170461239891) (2369484495443) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (170461239891 : Int) * 2369484495443 = (170461239891 : Int) * 2369484495443 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082F02LogDown = q11EdgeS005G020082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082F02LogH0 : Rat := ((2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588 : Rat) / 2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865)
def q11EdgeS005G020082F02LogH1 : Rat := ((383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049 : Rat) / 1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155)
def q11EdgeS005G020082F02LogH2 : Rat := ((13678010088623554575440302934065464169782244243968732300517700803758181175648 : Rat) / 68137148889322972662678415142335829523748603805700113597647164109333393455865)
def q11EdgeS005G020082F02LogH3 : Rat := ((348145032474619904613642879704588555542335125232295 : Rat) / 2427203614892985980115691851099585207950610891810077)
def q11EdgeS005G020082F02LogH4 : Rat := ((62020537824339044612655668 : Rat) / 555831220640332060488858651)
def q11EdgeS005G020082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F02LogP1 : Rat := ((29057034305177049691881 : Rat) / 5614456774144768287766249)
def q11EdgeS005G020082F02LogP2 : Rat := ((844311242612235910966383140548805157037318161 : Rat) / 31522124868740077663840153910384223479878063530001)
def q11EdgeS005G020082F02LogP3 : Rat := ((24533180740830401723059281222297349458777425039672674104223615550841 : Rat) / 176979607504734993929034844525547609152593776118701593760122504180086736249)
def q11EdgeS005G020082F02LogP4 : Rat := ((712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921 : Rat) / 993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001)
def q11EdgeS005G020082F02LogP5 : Rat := ((20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401 : Rat) / 5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249)
def q11EdgeS005G020082F02LogP6 : Rat := ((601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281 : Rat) / 31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001)
theorem q11EdgeS005G020082F02LogH6_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 6 0 = q11EdgeS005G020082F02LogH6 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082F02LogH5_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 5 1 = q11EdgeS005G020082F02LogH5 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29057034305177049691881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5614456774144768287766249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH6)) = q11EdgeS005G020082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 5 0 q11EdgeS005G020082F02LogH6 q11EdgeS005G020082F02LogH5 q11EdgeS005G020082F02LogH6_exact hBridge32
theorem q11EdgeS005G020082F02LogH4_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 4 2 = q11EdgeS005G020082F02LogH4 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH4 = N3.frac (62020537824339044612655668) (555831220640332060488858651) := by simp only [q11EdgeS005G020082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61759024515592451165428739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29057034305177049691881 : Int) * (1 : Int) * (61759024515592451165428739 : Int) = (29057034305177049691881 : Int) * 5614456774144768287766249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH5) = N3.frac (29057034305177049691881) (61759024515592451165428739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61759024515592451165428739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (555831220640332060488858651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61759024515592451165428739 + (29057034305177049691881 : Int) * 9) * (555831220640332060488858651 : Int) = (62020537824339044612655668 : Int) * 9 * 61759024515592451165428739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH5)) = N3.frac (62020537824339044612655668) (555831220640332060488858651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555831220640332060488858651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (555831220640332060488858651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62020537824339044612655668 : Int) * 555831220640332060488858651 = (62020537824339044612655668 : Int) * 555831220640332060488858651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH5)) = q11EdgeS005G020082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 4 1 q11EdgeS005G020082F02LogH5 q11EdgeS005G020082F02LogH4 q11EdgeS005G020082F02LogH5_exact hBridge32
theorem q11EdgeS005G020082F02LogH3_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 3 3 = q11EdgeS005G020082F02LogH3 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH3 = N3.frac (348145032474619904613642879704588555542335125232295) (2427203614892985980115691851099585207950610891810077) := by simp only [q11EdgeS005G020082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F02LogH4 = N3.frac (62020537824339044612655668) (555831220640332060488858651) := by simp only [q11EdgeS005G020082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (555831220640332060488858651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (346743373556140854302241693014226458278658698830011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29057034305177049691881 : Int) * (62020537824339044612655668 : Int) * (346743373556140854302241693014226458278658698830011 : Int) = (200236988354150044485883812908871037668060914612 : Int) * 5614456774144768287766249 * 555831220640332060488858651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH4) = N3.frac (200236988354150044485883812908871037668060914612) (346743373556140854302241693014226458278658698830011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (346743373556140854302241693014226458278658698830011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2427203614892985980115691851099585207950610891810077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 346743373556140854302241693014226458278658698830011 + (200236988354150044485883812908871037668060914612 : Int) * 7) * (2427203614892985980115691851099585207950610891810077 : Int) = (348145032474619904613642879704588555542335125232295 : Int) * 7 * 346743373556140854302241693014226458278658698830011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH4)) = N3.frac (348145032474619904613642879704588555542335125232295) (2427203614892985980115691851099585207950610891810077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2427203614892985980115691851099585207950610891810077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2427203614892985980115691851099585207950610891810077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (348145032474619904613642879704588555542335125232295 : Int) * 2427203614892985980115691851099585207950610891810077 = (348145032474619904613642879704588555542335125232295 : Int) * 2427203614892985980115691851099585207950610891810077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH4)) = q11EdgeS005G020082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 3 2 q11EdgeS005G020082F02LogH4 q11EdgeS005G020082F02LogH3 q11EdgeS005G020082F02LogH4_exact hBridge32
theorem q11EdgeS005G020082F02LogH2_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 2 4 = q11EdgeS005G020082F02LogH2 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH2 = N3.frac (13678010088623554575440302934065464169782244243968732300517700803758181175648) (68137148889322972662678415142335829523748603805700113597647164109333393455865) := by simp only [q11EdgeS005G020082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F02LogH3 = N3.frac (348145032474619904613642879704588555542335125232295) (2427203614892985980115691851099585207950610891810077) := by simp only [q11EdgeS005G020082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2427203614892985980115691851099585207950610891810077 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13627429777864594532535683028467165904749720761140022719529432821866678691173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29057034305177049691881 : Int) * (348145032474619904613642879704588555542335125232295 : Int) * (13627429777864594532535683028467165904749720761140022719529432821866678691173 : Int) = (10116062151792008580923981119659653006504696565741916197653596378300496895 : Int) * 5614456774144768287766249 * 2427203614892985980115691851099585207950610891810077 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH3) = N3.frac (10116062151792008580923981119659653006504696565741916197653596378300496895) (13627429777864594532535683028467165904749720761140022719529432821866678691173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13627429777864594532535683028467165904749720761140022719529432821866678691173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68137148889322972662678415142335829523748603805700113597647164109333393455865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13627429777864594532535683028467165904749720761140022719529432821866678691173 + (10116062151792008580923981119659653006504696565741916197653596378300496895 : Int) * 5) * (68137148889322972662678415142335829523748603805700113597647164109333393455865 : Int) = (13678010088623554575440302934065464169782244243968732300517700803758181175648 : Int) * 5 * 13627429777864594532535683028467165904749720761140022719529432821866678691173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH3)) = N3.frac (13678010088623554575440302934065464169782244243968732300517700803758181175648) (68137148889322972662678415142335829523748603805700113597647164109333393455865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68137148889322972662678415142335829523748603805700113597647164109333393455865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68137148889322972662678415142335829523748603805700113597647164109333393455865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13678010088623554575440302934065464169782244243968732300517700803758181175648 : Int) * 68137148889322972662678415142335829523748603805700113597647164109333393455865 = (13678010088623554575440302934065464169782244243968732300517700803758181175648 : Int) * 68137148889322972662678415142335829523748603805700113597647164109333393455865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH3)) = q11EdgeS005G020082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 2 3 q11EdgeS005G020082F02LogH3 q11EdgeS005G020082F02LogH2 q11EdgeS005G020082F02LogH3_exact hBridge32
theorem q11EdgeS005G020082F02LogH1_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 1 5 = q11EdgeS005G020082F02LogH1 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH1 = N3.frac (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049) (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155) := by simp only [q11EdgeS005G020082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F02LogH2 = N3.frac (13678010088623554575440302934065464169782244243968732300517700803758181175648) (68137148889322972662678415142335829523748603805700113597647164109333393455865) := by simp only [q11EdgeS005G020082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68137148889322972662678415142335829523748603805700113597647164109333393455865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (382553077152570038517772906420890193724355034653231980829215361194287241035288137213625189555418100385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29057034305177049691881 : Int) * (13678010088623554575440302934065464169782244243968732300517700803758181175648 : Int) * (382553077152570038517772906420890193724355034653231980829215361194287241035288137213625189555418100385 : Int) = (397442408371692403001344602675713038901496606066831435617763751360932374569301098628621452740513888 : Int) * 5614456774144768287766249 * 68137148889322972662678415142335829523748603805700113597647164109333393455865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH2) = N3.frac (397442408371692403001344602675713038901496606066831435617763751360932374569301098628621452740513888) (382553077152570038517772906420890193724355034653231980829215361194287241035288137213625189555418100385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (382553077152570038517772906420890193724355034653231980829215361194287241035288137213625189555418100385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 382553077152570038517772906420890193724355034653231980829215361194287241035288137213625189555418100385 + (397442408371692403001344602675713038901496606066831435617763751360932374569301098628621452740513888 : Int) * 3) * (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 : Int) = (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049 : Int) * 3 * 382553077152570038517772906420890193724355034653231980829215361194287241035288137213625189555418100385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH2)) = N3.frac (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049) (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049 : Int) * 1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 = (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049 : Int) * 1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH2)) = q11EdgeS005G020082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 1 4 q11EdgeS005G020082F02LogH2 q11EdgeS005G020082F02LogH1 q11EdgeS005G020082F02LogH2_exact hBridge32
theorem q11EdgeS005G020082F02LogH0_exact : hsum (q11EdgeS005G020082F02LogY ^ 2) 0 6 = q11EdgeS005G020082F02LogH0 := by
  have hBridge1 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge8 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F02LogH0 = N3.frac (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588) (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865) := by simp only [q11EdgeS005G020082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F02LogH1 = N3.frac (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049) (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155) := by simp only [q11EdgeS005G020082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29057034305177049691881 : Int) * (383745404377685115726776940228917332841059524471432475136068652448370038158996040509511053913639642049 : Int) * (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) = (3716834459818811863255557152535350392673505160833043444557684625378982862861917928320251611268613170923695656251014193834723 : Int) * 5614456774144768287766249 * 1147659231457710115553318719262670581173065103959695942487646083582861723105864411640875568666254301155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH1) = N3.frac (3716834459818811863255557152535350392673505160833043444557684625378982862861917928320251611268613170923695656251014193834723) (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 + (3716834459818811863255557152535350392673505160833043444557684625378982862861917928320251611268613170923695656251014193834723 : Int) * 1) * (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) = (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588 : Int) * 1 * 2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH1)) = N3.frac (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588) (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588 : Int) * 2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 = (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588 : Int) * 2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F02LogY ^ 2) * q11EdgeS005G020082F02LogH1)) = q11EdgeS005G020082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 0 5 q11EdgeS005G020082F02LogH1 q11EdgeS005G020082F02LogH0 q11EdgeS005G020082F02LogH1_exact hBridge32
theorem q11EdgeS005G020082F02LogP0_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F02LogP0 := by
  have hBridge1 : q11EdgeS005G020082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082F02LogP1_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F02LogP1 := by
  have hBridge1 : q11EdgeS005G020082F02LogP1 = N3.frac (29057034305177049691881) (5614456774144768287766249) := by simp only [q11EdgeS005G020082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge10 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29057034305177049691881 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 1 * 5614456774144768287766249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogP0 * (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29057034305177049691881 : Int) * 5614456774144768287766249 = (29057034305177049691881 : Int) * 5614456774144768287766249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F02LogP0 * (q11EdgeS005G020082F02LogY ^ 2)) = q11EdgeS005G020082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 0 q11EdgeS005G020082F02LogP0 q11EdgeS005G020082F02LogP1 q11EdgeS005G020082F02LogP0_exact hBridge19
theorem q11EdgeS005G020082F02LogP2_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F02LogP2 := by
  have hBridge1 : q11EdgeS005G020082F02LogP2 = N3.frac (844311242612235910966383140548805157037318161) (31522124868740077663840153910384223479878063530001) := by simp only [q11EdgeS005G020082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F02LogP1 = N3.frac (29057034305177049691881) (5614456774144768287766249) := by simp only [q11EdgeS005G020082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge10 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge9.trans hBridge8
  have hInt11 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31522124868740077663840153910384223479878063530001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29057034305177049691881 : Int) * (29057034305177049691881 : Int) * (31522124868740077663840153910384223479878063530001 : Int) = (844311242612235910966383140548805157037318161 : Int) * 5614456774144768287766249 * 5614456774144768287766249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogP1 * (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (844311242612235910966383140548805157037318161) (31522124868740077663840153910384223479878063530001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31522124868740077663840153910384223479878063530001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31522124868740077663840153910384223479878063530001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (844311242612235910966383140548805157037318161 : Int) * 31522124868740077663840153910384223479878063530001 = (844311242612235910966383140548805157037318161 : Int) * 31522124868740077663840153910384223479878063530001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F02LogP1 * (q11EdgeS005G020082F02LogY ^ 2)) = q11EdgeS005G020082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 1 q11EdgeS005G020082F02LogP1 q11EdgeS005G020082F02LogP2 q11EdgeS005G020082F02LogP1_exact hBridge19
theorem q11EdgeS005G020082F02LogP3_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F02LogP3 := by
  have hBridge1 : q11EdgeS005G020082F02LogP3 = N3.frac (24533180740830401723059281222297349458777425039672674104223615550841) (176979607504734993929034844525547609152593776118701593760122504180086736249) := by simp only [q11EdgeS005G020082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F02LogP2 = N3.frac (844311242612235910966383140548805157037318161) (31522124868740077663840153910384223479878063530001) := by simp only [q11EdgeS005G020082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge10 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge9.trans hBridge8
  have hInt11 : (31522124868740077663840153910384223479878063530001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (176979607504734993929034844525547609152593776118701593760122504180086736249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (844311242612235910966383140548805157037318161 : Int) * (29057034305177049691881 : Int) * (176979607504734993929034844525547609152593776118701593760122504180086736249 : Int) = (24533180740830401723059281222297349458777425039672674104223615550841 : Int) * 31522124868740077663840153910384223479878063530001 * 5614456774144768287766249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogP2 * (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (24533180740830401723059281222297349458777425039672674104223615550841) (176979607504734993929034844525547609152593776118701593760122504180086736249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176979607504734993929034844525547609152593776118701593760122504180086736249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (176979607504734993929034844525547609152593776118701593760122504180086736249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24533180740830401723059281222297349458777425039672674104223615550841 : Int) * 176979607504734993929034844525547609152593776118701593760122504180086736249 = (24533180740830401723059281222297349458777425039672674104223615550841 : Int) * 176979607504734993929034844525547609152593776118701593760122504180086736249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F02LogP2 * (q11EdgeS005G020082F02LogY ^ 2)) = q11EdgeS005G020082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 2 q11EdgeS005G020082F02LogP2 q11EdgeS005G020082F02LogP3 q11EdgeS005G020082F02LogP2_exact hBridge19
theorem q11EdgeS005G020082F02LogP4_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F02LogP4 := by
  have hBridge1 : q11EdgeS005G020082F02LogP4 = N3.frac (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921) (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001) := by simp only [q11EdgeS005G020082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F02LogP3 = N3.frac (24533180740830401723059281222297349458777425039672674104223615550841) (176979607504734993929034844525547609152593776118701593760122504180086736249) := by simp only [q11EdgeS005G020082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge10 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge9.trans hBridge8
  have hInt11 : (176979607504734993929034844525547609152593776118701593760122504180086736249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24533180740830401723059281222297349458777425039672674104223615550841 : Int) * (29057034305177049691881 : Int) * (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 : Int) = (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921 : Int) * 176979607504734993929034844525547609152593776118701593760122504180086736249 * 5614456774144768287766249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogP3 * (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921) (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921 : Int) * 993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 = (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921 : Int) * 993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F02LogP3 * (q11EdgeS005G020082F02LogY ^ 2)) = q11EdgeS005G020082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 3 q11EdgeS005G020082F02LogP3 q11EdgeS005G020082F02LogP4 q11EdgeS005G020082F02LogP3_exact hBridge19
theorem q11EdgeS005G020082F02LogP5_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F02LogP5 := by
  have hBridge1 : q11EdgeS005G020082F02LogP5 = N3.frac (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401) (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249) := by simp only [q11EdgeS005G020082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F02LogP4 = N3.frac (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921) (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001) := by simp only [q11EdgeS005G020082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge10 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge9.trans hBridge8
  have hInt11 : (993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (712861474401417889144889549966081511367373897525974402631743363603166527414505199140421921 : Int) * (29057034305177049691881 : Int) * (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 : Int) = (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401 : Int) * 993644356240441658487721834859455048634688401696706443712247691413733093598151005749675817027060001 * 5614456774144768287766249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogP4 * (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401) (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401 : Int) * 5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 = (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401 : Int) * 5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F02LogP4 * (q11EdgeS005G020082F02LogY ^ 2)) = q11EdgeS005G020082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 4 q11EdgeS005G020082F02LogP4 q11EdgeS005G020082F02LogP5 q11EdgeS005G020082F02LogP4_exact hBridge19
theorem q11EdgeS005G020082F02LogP6_exact : (q11EdgeS005G020082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F02LogP6 := by
  have hBridge1 : q11EdgeS005G020082F02LogP6 = N3.frac (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281) (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001) := by simp only [q11EdgeS005G020082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F02LogP5 = N3.frac (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401) (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249) := by simp only [q11EdgeS005G020082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge10 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge9.trans hBridge8
  have hInt11 : (5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20713640316521090849920349174983066171615302283762317193375545034353541391746807709658767155748884152165388123401 : Int) * (29057034305177049691881 : Int) * (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 : Int) = (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281 : Int) * 5578773286984865034349709944901965416695184309668874686643360196333479038973851777639676895917758892759913028112155985706249 * 5614456774144768287766249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F02LogP5 * (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281) (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281 : Int) * 31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 = (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281 : Int) * 31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F02LogP5 * (q11EdgeS005G020082F02LogY ^ 2)) = q11EdgeS005G020082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02LogY ^ 2) 5 q11EdgeS005G020082F02LogP5 q11EdgeS005G020082F02LogP6 q11EdgeS005G020082F02LogP5_exact hBridge19
def q11EdgeS005G020082F02LogPositive : QI := ⟨((2444842138251 : Rat) / 1099511627776), ((2444842138253 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082F02LogPositive_exact : logPos q11EdgeS005G020082F02LogArgument q11EdgeS005G020082F02LogK = q11EdgeS005G020082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082F02LogArgument q11EdgeS005G020082F02LogK q11EdgeS005G020082F02LogDown q11EdgeS005G020082F02LogUp q11EdgeS005G020082F02LogY q11EdgeS005G020082F02LogH0 q11EdgeS005G020082F02LogP6 q11EdgeS005G020082F02LogPositive
    q11EdgeS005G020082F02LogDown_exact q11EdgeS005G020082F02LogUp_exact q11EdgeS005G020082F02LogY_exact q11EdgeS005G020082F02LogH0_exact q11EdgeS005G020082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F02LogDown = N3.frac (1269972867667) (1099511627776) := by simp only [q11EdgeS005G020082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F02LogUp = N3.frac (317493216917) (274877906944) := by simp only [q11EdgeS005G020082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F02LogY = N3.frac (170461239891) (2369484495443) := by simp only [q11EdgeS005G020082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082F02LogH0 = N3.frac (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588) (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865) := by simp only [q11EdgeS005G020082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F02LogP6 = N3.frac (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281) (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001) := by simp only [q11EdgeS005G020082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1269972867667 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2369484495443 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2369484495443 ≤ (170461239891 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (170461239891 : Int) * (2151544549948991850087893885939792035820319464383349797802251360213768412867794852319595856539605786883490211479431068690740588 : Int) * (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) = (366754951665028731571436389126135082200618741190506820269335913693280230466975509589425547101767363180518446206345621412290830661518395908 : Int) * 2369484495443 * 2147827715489173038224638328787256685427645959222516754357693675588389430004932934391275604928337173712566515823180054496905865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0) = N3.frac (366754951665028731571436389126135082200618741190506820269335913693280230466975509589425547101767363180518446206345621412290830661518395908) (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (366754951665028731571436389126135082200618741190506820269335913693280230466975509589425547101767363180518446206345621412290830661518395908 : Int) * (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) = (733509903330057463142872778252270164401237482381013640538671827386560460933951019178851094203534726361036892412691242824581661323036791816 : Int) * 1 * 5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) = N3.frac (733509903330057463142872778252270164401237482381013640538671827386560460933951019178851094203534726361036892412691242824581661323036791816) (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (74216475568813773420889078179229285256936397218920058861074263823958990594241931291146090066394025089031866318119639416046273408908284141167584278332654065865443 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (170461239891 : Int) * (601876957262251738717931110943877807777533540141303618691609324699808984660877169557223229309963044807516185412252876157505923855807281 : Int) * (74216475568813773420889078179229285256936397218920058861074263823958990594241931291146090066394025089031866318119639416046273408908284141167584278332654065865443 : Int) = (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * 2369484495443 * 31321781472530050984173359443417876015053763052478316313619249784128957948666721670144008419232230240574749285939102750860267135986127564816890590001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) = N3.frac (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371) (74216475568813773420889078179229285256936397218920058861074263823958990594241931291146090066394025089031866318119639416046273408908284141167584278332654065865443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2369484495443 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (170461239891 : Int) * (170461239891 : Int) * (5614456774144768287766249 : Int) = (29057034305177049691881 : Int) * 2369484495443 * 2369484495443 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) = N3.frac (29057034305177049691881) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082F02LogY ^ 2) = (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogY) := pow_two q11EdgeS005G020082F02LogY
  have hBridge38 : (q11EdgeS005G020082F02LogY ^ 2) = N3.frac (29057034305177049691881) (5614456774144768287766249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5614456774144768287766249 - (29057034305177049691881 : Int) * 1) * (5614456774144768287766249 : Int) = (5585399739839591238074368 : Int) * 1 * 5614456774144768287766249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2)) = N3.frac (5585399739839591238074368) (5614456774144768287766249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74216475568813773420889078179229285256936397218920058861074263823958990594241931291146090066394025089031866318119639416046273408908284141167584278332654065865443 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5614456774144768287766249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (73832375955375953271913405961795962380690423871936739399198673021238134556738633535346222935381228156072449258141805201491554224602399151693705005367585172094976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5585399739839591238074368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * 5614456774144768287766249 * (73832375955375953271913405961795962380690423871936739399198673021238134556738633535346222935381228156072449258141805201491554224602399151693705005367585172094976 : Int) = (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * 74216475568813773420889078179229285256936397218920058861074263823958990594241931291146090066394025089031866318119639416046273408908284141167584278332654065865443 * (5585399739839591238074368 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))) = N3.frac (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371) (73832375955375953271913405961795962380690423871936739399198673021238134556738633535346222935381228156072449258141805201491554224602399151693705005367585172094976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (73832375955375953271913405961795962380690423871936739399198673021238134556738633535346222935381228156072449258141805201491554224602399151693705005367585172094976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * (36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 : Int) = (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * 1 * 73832375955375953271913405961795962380690423871936739399198673021238134556738633535346222935381228156072449258141805201491554224602399151693705005367585172094976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2)))) = N3.frac (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371) (36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G020082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G020082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G020082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((317493216917 : Int) * 1099511627776 - (1269972867667 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082F02LogUp - q11EdgeS005G020082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1269972867667 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1269972867667 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1269972867667 : Int) = (1 : Int) * 1099511627776 * (1269972867667 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082F02LogUp - q11EdgeS005G020082F02LogDown) / q11EdgeS005G020082F02LogDown) = N3.frac (1) (1269972867667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((733509903330057463142872778252270164401237482381013640538671827386560460933951019178851094203534726361036892412691242824581661323036791816 : Int) * 36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 - (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * 5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195) * (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) = (292639001659241976708339369545672094441387070934533101101874316636120602265452604075401368384031803194791766025386208091406912650574078544274692246304136010576187 : Int) * 5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 * 36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) = N3.frac (292639001659241976708339369545672094441387070934533101101874316636120602265452604075401368384031803194791766025386208091406912650574078544274692246304136010576187) (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((292639001659241976708339369545672094441387070934533101101874316636120602265452604075401368384031803194791766025386208091406912650574078544274692246304136010576187 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840) * (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 : Int) = (430556966584098631267295233596999171438231253491782143698472558959942333405418342231173991193611107096188051297087536947813878839597171278278215602426252058928366194269796253259 : Int) * 2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogK : Rat) * L2.lo)) = N3.frac (430556966584098631267295233596999171438231253491782143698472558959942333405418342231173991193611107096188051297087536947813878839597171278278215602426252058928366194269796253259) (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((733509903330057463142872778252270164401237482381013640538671827386560460933951019178851094203534726361036892412691242824581661323036791816 : Int) * 36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 + (102596692396745848232429107885816490429357330346325234183256808646506650896154922482378911143243312977278798401423272253439331586638344620005446371 : Int) * 5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195) * (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) = (292639001659253262344503011588977661643254510748480330408212412411880760514403719806999945425504864875017522789813708759231069210521956870749222464212336609676997 : Int) * 5089244470734354532407026502977631649358654256371602864263853770446707054704232879047165099084775612227301313853864267233342236734192473195 * 36916187977687976635956702980897981190345211935968369699599336510619067278369316767673111467690614078036224629070902600745777112301199575846852502683792586047488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) = N3.frac (292639001659253262344503011588977661643254510748480330408212412411880760514403719806999945425504864875017522789813708759231069210521956870749222464212336609676997) (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1269972867667 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((292639001659253262344503011588977661643254510748480330408212412411880760514403719806999945425504864875017522789813708759231069210521956870749222464212336609676997 : Int) * 1269972867667 + (1 : Int) * 2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840) * (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) = (292639001660852029050836479516409528230017056087252807439028392950403324468433060925964766502955872709866927921590779341089093713451526465815652380909342808952517 : Int) * 2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 * 1269972867667 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogUp - q11EdgeS005G020082F02LogDown) / q11EdgeS005G020082F02LogDown)) = N3.frac (292639001660852029050836479516409528230017056087252807439028392950403324468433060925964766502955872709866927921590779341089093713451526465815652380909342808952517) (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((292639001660852029050836479516409528230017056087252807439028392950403324468433060925964766502955872709866927921590779341089093713451526465815652380909342808952517 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840) * (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 : Int) = (430556966584252177824587054217255209143992480254989376482129731762268297684918764458539060031716786301294903379184926414343549376274927287443408526747894431859947754685333684661 : Int) * 2030390338772838714977618663949388965468986656478260333477963508084048700310312422222021130722983774291992354598899643041017741176565976671576887647608592232611840 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogUp - q11EdgeS005G020082F02LogDown) / q11EdgeS005G020082F02LogDown)) + ((q11EdgeS005G020082F02LogK : Rat) * L2.hi)) = N3.frac (430556966584252177824587054217255209143992480254989376482129731762268297684918764458539060031716786301294903379184926414343549376274927287443408526747894431859947754685333684661) (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2444842138251 : Int) * 193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 ≤ (430556966584098631267295233596999171438231253491782143698472558959942333405418342231173991193611107096188051297087536947813878839597171278278215602426252058928366194269796253259 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (430556966584098631267295233596999171438231253491782143698472558959942333405418342231173991193611107096188051297087536947813878839597171278278215602426252058928366194269796253259 : Int) * 1099511627776 < ((2444842138251 : Int)+1) * 193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogK : Rat) * L2.lo))) = N3.frac (2444842138251) 1099511627776 := root129_rdn_cert (2444842138251 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2444842138253 : Int)-1) * 193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 < (430556966584252177824587054217255209143992480254989376482129731762268297684918764458539060031716786301294903379184926414343549376274927287443408526747894431859947754685333684661 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (430556966584252177824587054217255209143992480254989376482129731762268297684918764458539060031716786301294903379184926414343549376274927287443408526747894431859947754685333684661 : Int) * 1099511627776 ≤ (2444842138253 : Int) * 193633111836704131601106516261042496249102273605180772159382201012043828993827097150995362350748422078322635135545696548558973424584005038411797299157008384000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogUp - q11EdgeS005G020082F02LogDown) / q11EdgeS005G020082F02LogDown)) + ((q11EdgeS005G020082F02LogK : Rat) * L2.hi))) = N3.frac (2444842138253) 1099511627776 := root129_rup_cert (2444842138253 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082F02LogPositive.lo = N3.frac (2444842138251) (1099511627776) := by simp only [q11EdgeS005G020082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082F02LogPositive.hi = N3.frac (2444842138253) (1099511627776) := by simp only [q11EdgeS005G020082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2444842138251 : Int) * 1099511627776 = (2444842138251 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogK : Rat) * L2.lo))) = q11EdgeS005G020082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2444842138253 : Int) * 1099511627776 = (2444842138253 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F02LogY * q11EdgeS005G020082F02LogP6) / ((1 : Rat) - (q11EdgeS005G020082F02LogY ^ 2))))) + ((q11EdgeS005G020082F02LogUp - q11EdgeS005G020082F02LogDown) / q11EdgeS005G020082F02LogDown)) + ((q11EdgeS005G020082F02LogK : Rat) * L2.hi))) = q11EdgeS005G020082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082F02LogValue : QI := ⟨((2444842138251 : Rat) / 1099511627776), ((2444842138253 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082F02LogValue_exact : logI q11EdgeS005G020082F02LogArgument = q11EdgeS005G020082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082F02LogArgument q11EdgeS005G020082F02LogK q11EdgeS005G020082F02LogPositive q11EdgeS005G020082F02LogValue q11EdgeS005G020082F02LogK_exact q11EdgeS005G020082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F02LogArgument = N3.frac (5135231749133518586141998008221452780231780201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (5135231749133518586141998008221452780231780201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F02LogPositive.lo = N3.frac (2444842138251) (1099511627776) := by simp only [q11EdgeS005G020082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082F02LogPositive.hi = N3.frac (2444842138253) (1099511627776) := by simp only [q11EdgeS005G020082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082F02LogValue.lo = N3.frac (2444842138251) (1099511627776) := by simp only [q11EdgeS005G020082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082F02LogValue.hi = N3.frac (2444842138253) (1099511627776) := by simp only [q11EdgeS005G020082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2444842138251 : Int) * 1099511627776 = (2444842138251 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F02LogPositive.lo = q11EdgeS005G020082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2444842138253 : Int) * 1099511627776 = (2444842138253 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082F02LogPositive.hi = q11EdgeS005G020082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082F02AtanMagnitude : Rat := ((68177751929907014885101 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082F02AtanReduced : Rat := ((22068663097650000000000 : Rat) / 68177751929907014885101)
def q11EdgeS005G020082F02AtanRatio : Rat := ((1182170615334881477347 : Rat) / 17339980636310474090612)
def q11EdgeS005G020082F02AtanDown : Rat := ((74960310789 : Rat) / 1099511627776)
def q11EdgeS005G020082F02AtanUp : Rat := ((37480155395 : Rat) / 549755813888)
def q11EdgeS005G020082F02AtanIndex : Nat := 1
theorem q11EdgeS005G020082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082F02AtanArgument = q11EdgeS005G020082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082F02AtanArgument = N3.frac (68177751929907014885101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 22068663097650000000000 ≤ (68177751929907014885101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082F02AtanMagnitude = N3.frac (68177751929907014885101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68177751929907014885101 : Int) * 22068663097650000000000 = (68177751929907014885101 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F02AtanArgument = q11EdgeS005G020082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082F02AtanMagnitude = q11EdgeS005G020082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G020082F02AtanMagnitude = N3.frac (68177751929907014885101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 22068663097650000000000 < (68177751929907014885101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 22068663097650000000000 * (68177751929907014885101 : Int) = (22068663097650000000000 : Int) * 1 * (68177751929907014885101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G020082F02AtanMagnitude) = N3.frac (22068663097650000000000) (68177751929907014885101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G020082F02AtanReduced = N3.frac (22068663097650000000000) (68177751929907014885101) := by simp only [q11EdgeS005G020082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (22068663097650000000000 : Int) * 68177751929907014885101 = (22068663097650000000000 : Int) * 68177751929907014885101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G020082F02AtanMagnitude) = q11EdgeS005G020082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G020082F02AtanIndex_exact : atIdx q11EdgeS005G020082F02AtanReduced = q11EdgeS005G020082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G020082F02AtanReduced = N3.frac (22068663097650000000000) (68177751929907014885101) := by simp only [q11EdgeS005G020082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (68177751929907014885101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 68177751929907014885101 ≤ (22068663097650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (68177751929907014885101 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (22068663097650000000000 : Int) * 8 < (3 : Int) * 68177751929907014885101 := by decide +kernel
  have hBridge25 : q11EdgeS005G020082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G020082F02AtanIndex]
theorem q11EdgeS005G020082F02AtanRatio_exact : (q11EdgeS005G020082F02AtanReduced - (q11EdgeS005G020082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082F02AtanReduced * ((q11EdgeS005G020082F02AtanIndex : Rat) / 4)) = q11EdgeS005G020082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G020082F02AtanReduced = N3.frac (22068663097650000000000) (68177751929907014885101) := by simp only [q11EdgeS005G020082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G020082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G020082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (272711007719628059540404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((22068663097650000000000 : Int) * 4 - (1 : Int) * 68177751929907014885101) * (272711007719628059540404 : Int) = (20096900460692985114899 : Int) * 68177751929907014885101 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082F02AtanReduced - ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (20096900460692985114899) (272711007719628059540404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22068663097650000000000 : Int) * (1 : Int) * (68177751929907014885101 : Int) = (5517165774412500000000 : Int) * 68177751929907014885101 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F02AtanReduced * ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5517165774412500000000) (68177751929907014885101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 68177751929907014885101 + (5517165774412500000000 : Int) * 1) * (68177751929907014885101 : Int) = (73694917704319514885101 : Int) * 1 * 68177751929907014885101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082F02AtanReduced * ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (73694917704319514885101) (68177751929907014885101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272711007719628059540404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (68177751929907014885101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17339980636310474090612 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (73694917704319514885101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (20096900460692985114899 : Int) * 68177751929907014885101 * (17339980636310474090612 : Int) = (1182170615334881477347 : Int) * 272711007719628059540404 * (73694917704319514885101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082F02AtanReduced - ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F02AtanReduced * ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1182170615334881477347) (17339980636310474090612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082F02AtanRatio = N3.frac (1182170615334881477347) (17339980636310474090612) := by simp only [q11EdgeS005G020082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (17339980636310474090612 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (17339980636310474090612 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1182170615334881477347 : Int) * 17339980636310474090612 = (1182170615334881477347 : Int) * 17339980636310474090612 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082F02AtanReduced - ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F02AtanReduced * ((q11EdgeS005G020082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082F02AtanDown_exact : rdn q11EdgeS005G020082F02AtanRatio = q11EdgeS005G020082F02AtanDown := by
  have hBridge1 : q11EdgeS005G020082F02AtanRatio = N3.frac (1182170615334881477347) (17339980636310474090612) := by simp only [q11EdgeS005G020082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17339980636310474090612 : Nat) := by decide +kernel
  have hInt3 : (74960310789 : Int) * 17339980636310474090612 ≤ (1182170615334881477347 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1182170615334881477347 : Int) * 1099511627776 < ((74960310789 : Int)+1) * 17339980636310474090612 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082F02AtanRatio) = N3.frac (74960310789) 1099511627776 := root129_rdn_cert (74960310789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (74960310789 : Int) * 1099511627776 = (74960310789 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082F02AtanRatio) = q11EdgeS005G020082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082F02AtanUp_exact : rup q11EdgeS005G020082F02AtanRatio = q11EdgeS005G020082F02AtanUp := by
  have hBridge1 : q11EdgeS005G020082F02AtanRatio = N3.frac (1182170615334881477347) (17339980636310474090612) := by simp only [q11EdgeS005G020082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17339980636310474090612 : Nat) := by decide +kernel
  have hInt3 : ((74960310790 : Int)-1) * 17339980636310474090612 < (1182170615334881477347 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1182170615334881477347 : Int) * 1099511627776 ≤ (74960310790 : Int) * 17339980636310474090612 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082F02AtanRatio) = N3.frac (74960310790) 1099511627776 := root129_rup_cert (74960310790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F02AtanUp = N3.frac (37480155395) (549755813888) := by simp only [q11EdgeS005G020082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (74960310790 : Int) * 549755813888 = (37480155395 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082F02AtanRatio) = q11EdgeS005G020082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082F02AtanH0 : Rat := ((141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G020082F02AtanH1 : Rat := ((117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G020082F02AtanH2 : Rat := ((19371025281441414535179908691147146875700634143786504352621982122689037011 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G020082F02AtanH3 : Rat := ((16018621031213487704138734157180778048772116064535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G020082F02AtanH4 : Rat := ((13247612582018669693545247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F02AtanP1 : Rat := ((5619048193583469802521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082F02AtanP2 : Rat := ((31573702601813655128391820799559894737955441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082F02AtanP3 : Rat := ((177414156569462719393852240913950816304809561372034521203567466761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082F02AtanP4 : Rat := ((996898695987774375288905677320338606675931302379927158818779571155624909944740901504481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082F02AtanP5 : Rat := ((5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082F02AtanP6 : Rat := ((31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082F02AtanH6_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 6 0 = q11EdgeS005G020082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082F02AtanH5_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 5 1 = q11EdgeS005G020082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5619048193583469802521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH6)) = q11EdgeS005G020082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F02AtanDown ^ 2) 5 0 q11EdgeS005G020082F02AtanH6 q11EdgeS005G020082F02AtanH5 q11EdgeS005G020082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d442e9d4d41f6797 : q11EdgeS005G020082F02AtanH4 = N3.frac (13247612582018669693545247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanH4_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 4 2 = q11EdgeS005G020082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH4 = N3.frac (13247612582018669693545247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d442e9d4d41f6797
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5619048193583469802521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5619048193583469802521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH5) = N3.frac (-5619048193583469802521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5619048193583469802521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247612582018669693545247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH5)) = N3.frac (13247612582018669693545247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247612582018669693545247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247612582018669693545247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH5)) = q11EdgeS005G020082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F02AtanDown ^ 2) 4 1 q11EdgeS005G020082F02AtanH5 q11EdgeS005G020082F02AtanH4 q11EdgeS005G020082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_028f099b72465bd8 : q11EdgeS005G020082F02AtanH3 = N3.frac (16018621031213487704138734157180778048772116064535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanH3_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 3 3 = q11EdgeS005G020082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH3 = N3.frac (16018621031213487704138734157180778048772116064535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_028f099b72465bd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F02AtanH4 = N3.frac (13247612582018669693545247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d442e9d4d41f6797
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5619048193583469802521 : Int) * (13247612582018669693545247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8270997060920628014542714671190738206163129743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH4) = N3.frac (-8270997060920628014542714671190738206163129743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8270997060920628014542714671190738206163129743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16018621031213487704138734157180778048772116064535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH4)) = N3.frac (16018621031213487704138734157180778048772116064535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16018621031213487704138734157180778048772116064535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16018621031213487704138734157180778048772116064535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH4)) = q11EdgeS005G020082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F02AtanDown ^ 2) 3 2 q11EdgeS005G020082F02AtanH4 q11EdgeS005G020082F02AtanH3 q11EdgeS005G020082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3ccd14e8cacecf0 : q11EdgeS005G020082F02AtanH2 = N3.frac (19371025281441414535179908691147146875700634143786504352621982122689037011) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanH2_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 2 4 = q11EdgeS005G020082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH2 = N3.frac (19371025281441414535179908691147146875700634143786504352621982122689037011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3ccd14e8cacecf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F02AtanH3 = N3.frac (16018621031213487704138734157180778048772116064535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_028f099b72465bd8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5619048193583469802521 : Int) * (16018621031213487704138734157180778048772116064535 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-12858486224162618047272763404991359680337744369060837343137218305956105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH3) = N3.frac (-12858486224162618047272763404991359680337744369060837343137218305956105) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-12858486224162618047272763404991359680337744369060837343137218305956105 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19371025281441414535179908691147146875700634143786504352621982122689037011 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH3)) = N3.frac (19371025281441414535179908691147146875700634143786504352621982122689037011) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19371025281441414535179908691147146875700634143786504352621982122689037011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19371025281441414535179908691147146875700634143786504352621982122689037011 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH3)) = q11EdgeS005G020082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F02AtanDown ^ 2) 2 3 q11EdgeS005G020082F02AtanH3 q11EdgeS005G020082F02AtanH2 q11EdgeS005G020082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8ce78e964d7b965 : q11EdgeS005G020082F02AtanH1 = N3.frac (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanH1_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 1 5 = q11EdgeS005G020082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH1 = N3.frac (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8ce78e964d7b965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F02AtanH2 = N3.frac (19371025281441414535179908691147146875700634143786504352621982122689037011) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3ccd14e8cacecf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5619048193583469802521 : Int) * (19371025281441414535179908691147146875700634143786504352621982122689037011 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-108846724615543105074858521445967691080241681263115290597776765072383392575258635941299830104731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH2) = N3.frac (-108846724615543105074858521445967691080241681263115290597776765072383392575258635941299830104731) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-108846724615543105074858521445967691080241681263115290597776765072383392575258635941299830104731 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH2)) = N3.frac (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH2)) = q11EdgeS005G020082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F02AtanDown ^ 2) 1 4 q11EdgeS005G020082F02AtanH2 q11EdgeS005G020082F02AtanH1 q11EdgeS005G020082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49e74276919984e7 : q11EdgeS005G020082F02AtanH0 = N3.frac (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanH0_exact : hsum (-q11EdgeS005G020082F02AtanDown ^ 2) 0 6 = q11EdgeS005G020082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge8 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (-5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F02AtanH0 = N3.frac (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49e74276919984e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F02AtanH1 = N3.frac (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8ce78e964d7b965
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5619048193583469802521 : Int) * (117152746801803425216501618274987463229908023685826556475293958135004934740209454343439015291197487 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-219428976763338385215078336929125891081684161297516698424958525351871449388837543200082501013882045365817562683167154909 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH1) = N3.frac (-219428976763338385215078336929125891081684161297516698424958525351871449388837543200082501013882045365817562683167154909) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-219428976763338385215078336929125891081684161297516698424958525351871449388837543200082501013882045365817562683167154909 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH1)) = N3.frac (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F02AtanDown ^ 2)) * q11EdgeS005G020082F02AtanH1)) = q11EdgeS005G020082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F02AtanDown ^ 2) 0 5 q11EdgeS005G020082F02AtanH1 q11EdgeS005G020082F02AtanH0 q11EdgeS005G020082F02AtanH1_exact hBridge33
theorem q11EdgeS005G020082F02AtanP0_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbc1372b7660c55a : q11EdgeS005G020082F02AtanP1 = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanP1_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP1 = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbc1372b7660c55a
  have hBridge2 : q11EdgeS005G020082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge10 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5619048193583469802521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F02AtanP0 * (q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5619048193583469802521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5619048193583469802521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F02AtanP0 * (q11EdgeS005G020082F02AtanDown ^ 2)) = q11EdgeS005G020082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02AtanDown ^ 2) 0 q11EdgeS005G020082F02AtanP0 q11EdgeS005G020082F02AtanP1 q11EdgeS005G020082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42abf941588e834b : q11EdgeS005G020082F02AtanP2 = N3.frac (31573702601813655128391820799559894737955441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanP2_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP2 = N3.frac (31573702601813655128391820799559894737955441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42abf941588e834b
  have hBridge2 : q11EdgeS005G020082F02AtanP1 = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbc1372b7660c55a
  have hBridge3 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge10 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5619048193583469802521 : Int) * (5619048193583469802521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31573702601813655128391820799559894737955441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F02AtanP1 * (q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (31573702601813655128391820799559894737955441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31573702601813655128391820799559894737955441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31573702601813655128391820799559894737955441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F02AtanP1 * (q11EdgeS005G020082F02AtanDown ^ 2)) = q11EdgeS005G020082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02AtanDown ^ 2) 1 q11EdgeS005G020082F02AtanP1 q11EdgeS005G020082F02AtanP2 q11EdgeS005G020082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52821aeadcbad8d6 : q11EdgeS005G020082F02AtanP3 = N3.frac (177414156569462719393852240913950816304809561372034521203567466761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanP3_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP3 = N3.frac (177414156569462719393852240913950816304809561372034521203567466761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52821aeadcbad8d6
  have hBridge2 : q11EdgeS005G020082F02AtanP2 = N3.frac (31573702601813655128391820799559894737955441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42abf941588e834b
  have hBridge3 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge10 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31573702601813655128391820799559894737955441 : Int) * (5619048193583469802521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (177414156569462719393852240913950816304809561372034521203567466761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F02AtanP2 * (q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (177414156569462719393852240913950816304809561372034521203567466761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177414156569462719393852240913950816304809561372034521203567466761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (177414156569462719393852240913950816304809561372034521203567466761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F02AtanP2 * (q11EdgeS005G020082F02AtanDown ^ 2)) = q11EdgeS005G020082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02AtanDown ^ 2) 2 q11EdgeS005G020082F02AtanP2 q11EdgeS005G020082F02AtanP3 q11EdgeS005G020082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_187aaac3065557dc : q11EdgeS005G020082F02AtanP4 = N3.frac (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanP4_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP4 = N3.frac (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_187aaac3065557dc
  have hBridge2 : q11EdgeS005G020082F02AtanP3 = N3.frac (177414156569462719393852240913950816304809561372034521203567466761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52821aeadcbad8d6
  have hBridge3 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge10 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177414156569462719393852240913950816304809561372034521203567466761 : Int) * (5619048193583469802521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F02AtanP3 * (q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F02AtanP3 * (q11EdgeS005G020082F02AtanDown ^ 2)) = q11EdgeS005G020082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02AtanDown ^ 2) 3 q11EdgeS005G020082F02AtanP3 q11EdgeS005G020082F02AtanP4 q11EdgeS005G020082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e16e0f5bc8a8ba4 : q11EdgeS005G020082F02AtanP5 = N3.frac (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanP5_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP5 = N3.frac (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e16e0f5bc8a8ba4
  have hBridge2 : q11EdgeS005G020082F02AtanP4 = N3.frac (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_187aaac3065557dc
  have hBridge3 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge10 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (996898695987774375288905677320338606675931302379927158818779571155624909944740901504481 : Int) * (5619048193583469802521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F02AtanP4 * (q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F02AtanP4 * (q11EdgeS005G020082F02AtanDown ^ 2)) = q11EdgeS005G020082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02AtanDown ^ 2) 4 q11EdgeS005G020082F02AtanP4 q11EdgeS005G020082F02AtanP5 q11EdgeS005G020082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_43f21bb28c5a1c28 : q11EdgeS005G020082F02AtanP6 = N3.frac (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanP6_exact : (q11EdgeS005G020082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G020082F02AtanP6 = N3.frac (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_43f21bb28c5a1c28
  have hBridge2 : q11EdgeS005G020082F02AtanP5 = N3.frac (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e16e0f5bc8a8ba4
  have hBridge3 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74960310789 : Int) * (74960310789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5619048193583469802521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F02AtanDown ^ 2) = (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanDown) := pow_two q11EdgeS005G020082F02AtanDown
  have hBridge10 : (q11EdgeS005G020082F02AtanDown ^ 2) = N3.frac (5619048193583469802521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5601621816875820238840258428874411667858823236524124230475665800437686992019185626415751327276164040866596601 : Int) * (5619048193583469802521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F02AtanP5 * (q11EdgeS005G020082F02AtanDown ^ 2)) = N3.frac (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F02AtanP5 * (q11EdgeS005G020082F02AtanDown ^ 2)) = q11EdgeS005G020082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F02AtanDown ^ 2) 5 q11EdgeS005G020082F02AtanP5 q11EdgeS005G020082F02AtanP6 q11EdgeS005G020082F02AtanP5_exact hBridge19
def q11EdgeS005G020082F02AtanSeries : QI := ⟨((12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929 : Rat) / (55 * 2 ^ 520)), ((12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS005G020082F02AtanShifted : QI := ⟨((5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321 : Rat) / (5245208740234375 * 2 ^ 520)), ((5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS005G020082F02AtanPositive : QI := ⟨((22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433 : Rat) / (5245208740234375 * 2 ^ 520)), ((22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS005G020082F02AtanValue : QI := ⟨((691453720807 : Rat) / 549755813888), ((86431715101 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_7308860aea1eff1f : q11EdgeS005G020082F02AtanSeries.lo = N3.frac (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dd8ee092090d279 : q11EdgeS005G020082F02AtanSeries.hi = N3.frac (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanSeries_exact : atser q11EdgeS005G020082F02AtanRatio = q11EdgeS005G020082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082F02AtanRatio q11EdgeS005G020082F02AtanDown q11EdgeS005G020082F02AtanUp q11EdgeS005G020082F02AtanH0 q11EdgeS005G020082F02AtanP6 q11EdgeS005G020082F02AtanSeries
    q11EdgeS005G020082F02AtanDown_exact q11EdgeS005G020082F02AtanUp_exact q11EdgeS005G020082F02AtanH0_exact q11EdgeS005G020082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F02AtanDown = N3.frac (74960310789) (1099511627776) := by simp only [q11EdgeS005G020082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F02AtanUp = N3.frac (37480155395) (549755813888) := by simp only [q11EdgeS005G020082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F02AtanH0 = N3.frac (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49e74276919984e7
  have hBridge7 : q11EdgeS005G020082F02AtanP6 = N3.frac (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_43f21bb28c5a1c28
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74960310789 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (74960310789 : Int) * (141804314318016634045860476123236527197052134444309776507261306084383747761537428161430411929393698683608856895817944980771 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (10629695472499569470149379769129323943248079042581272659575438419319462391745428675436584541023644777661540093023538950121896788838319 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanH0) = N3.frac (10629695472499569470149379769129323943248079042581272659575438419319462391745428675436584541023644777661540093023538950121896788838319) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74960310789 : Int) * (31475782951253831793738042600355802545780195586452937694883982285629391516082381040042445302756521273772694858663826485490839831121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2359434472353094868485733017375192680811200861641718327730556567428749756518495174488702753646162033078491361147502862624362952953450434264469 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) = N3.frac (2359434472353094868485733017375192680811200861641718327730556567428749756518495174488702753646162033078491361147502862624362952953450434264469) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2359434472353094868485733017375192680811200861641718327730556567428749756518495174488702753646162033078491361147502862624362952953450434264469 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (181494959411776528345056385951937898523938527818593717517735120571442288962961167268361750280474002544499335472884835586489457919496187251113 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) / (13 : Rat)) = N3.frac (181494959411776528345056385951937898523938527818593717517735120571442288962961167268361750280474002544499335472884835586489457919496187251113) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((10629695472499569470149379769129323943248079042581272659575438419319462391745428675436584541023644777661540093023538950121896788838319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (181494959411776528345056385951937898523938527818593717517735120571442288962961167268361750280474002544499335472884835586489457919496187251113 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanH0) - ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) / (13 : Rat))) = N3.frac (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((10629695472499569470149379769129323943248079042581272659575438419319462391745428675436584541023644777661540093023538950121896788838319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (181494959411776528345056385951937898523938527818593717517735120571442288962961167268361750280474002544499335472884835586489457919496187251113 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (12850513311345464936710888566227144757373196315575378904634169014611817678014704243448049030696670507231453116835397372470821878147031376856675585563493569359 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanH0) + ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) / (13 : Rat))) = N3.frac (12850513311345464936710888566227144757373196315575378904634169014611817678014704243448049030696670507231453116835397372470821878147031376856675585563493569359) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((37480155395 : Int) * 1099511627776 - (74960310789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082F02AtanUp - q11EdgeS005G020082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((12850513311345464936710888566227144757373196315575378904634169014611817678014704243448049030696670507231453116835397372470821878147031376856675585563493569359 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanH0) + ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F02AtanUp - q11EdgeS005G020082F02AtanDown)) = N3.frac (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082F02AtanSeries.lo = N3.frac (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7308860aea1eff1f
  have hBridge52 : q11EdgeS005G020082F02AtanSeries.hi = N3.frac (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dd8ee092090d279
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanH0) - ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) / (13 : Rat))) = q11EdgeS005G020082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanH0) + ((q11EdgeS005G020082F02AtanDown * q11EdgeS005G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F02AtanUp - q11EdgeS005G020082F02AtanDown)) = q11EdgeS005G020082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24ad8b0057232826 : q11EdgeS005G020082F02AtanShifted.lo = N3.frac (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb301aae00542914 : q11EdgeS005G020082F02AtanShifted.hi = N3.frac (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanShifted_exact : atanS q11EdgeS005G020082F02AtanReduced = q11EdgeS005G020082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082F02AtanReduced q11EdgeS005G020082F02AtanRatio q11EdgeS005G020082F02AtanIndex q11EdgeS005G020082F02AtanSeries q11EdgeS005G020082F02AtanShifted
    q11EdgeS005G020082F02AtanIndex_exact q11EdgeS005G020082F02AtanRatio_exact q11EdgeS005G020082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F02AtanSeries.lo = N3.frac (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7308860aea1eff1f
  have hBridge9 : q11EdgeS005G020082F02AtanSeries.hi = N3.frac (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dd8ee092090d279
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((244978663126864154172 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (12850513311345444972265353270809026801170741602406541271396108969302890727151441384796263104968270987438922264695117477543919860815116863016304440982895946929 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G020082F02AtanSeries.lo) = N3.frac (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((244978663126864154174 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (12850513311517161106978268138953132605011820462391551802480742427909071310794099689083136139803287342899945175249187853682499242406281015519036441255339529039 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G020082F02AtanSeries.hi) = N3.frac (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082F02AtanShifted.lo = N3.frac (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24ad8b0057232826
  have hBridge21 : q11EdgeS005G020082F02AtanShifted.hi = N3.frac (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb301aae00542914
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G020082F02AtanSeries.lo) = q11EdgeS005G020082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt27 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt28 : (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G020082F02AtanSeries.hi) = q11EdgeS005G020082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_70e34fc5a5efab72 : q11EdgeS005G020082F02AtanPositive.lo = N3.frac (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed362aa2deda99d2 : q11EdgeS005G020082F02AtanPositive.hi = N3.frac (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F02AtanPositive_exact : atanP q11EdgeS005G020082F02AtanMagnitude = q11EdgeS005G020082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082F02AtanMagnitude q11EdgeS005G020082F02AtanReduced q11EdgeS005G020082F02AtanShifted q11EdgeS005G020082F02AtanPositive
    q11EdgeS005G020082F02AtanReduced_exact q11EdgeS005G020082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F02AtanMagnitude = N3.frac (68177751929907014885101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 22068663097650000000000 < (68177751929907014885101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G020082F02AtanShifted.lo = N3.frac (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24ad8b0057232826
  have hBridge24 : q11EdgeS005G020082F02AtanShifted.hi = N3.frac (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb301aae00542914
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt32 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt33 : ((157079632679489661923 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (5636030152362419506469373944891382320529127835055852121328338176393226085958419417915337585905089541189620371588095511218035191611627357410773753355194890363825766456114207 : Int) * 100000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433 : Int) * 100000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F02AtanShifted.hi) = N3.frac (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (5636030152346043379694540385907456564249651344659878233118570605886742780870437831979546769605471064481421472243608285050134087760528762774355056988653218847436723453412321 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F02AtanShifted.lo) = N3.frac (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G020082F02AtanPositive.lo = N3.frac (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70e34fc5a5efab72
  have hBridge46 : q11EdgeS005G020082F02AtanPositive.hi = N3.frac (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed362aa2deda99d2
  have hInt47 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt48 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt49 : (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F02AtanShifted.hi) = q11EdgeS005G020082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F02AtanShifted.lo) = q11EdgeS005G020082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G020082F02AtanValue_exact : atanI q11EdgeS005G020082F02AtanArgument = q11EdgeS005G020082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082F02AtanArgument q11EdgeS005G020082F02AtanMagnitude q11EdgeS005G020082F02AtanPositive q11EdgeS005G020082F02AtanValue
    q11EdgeS005G020082F02AtanMagnitude_exact q11EdgeS005G020082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F02AtanArgument = N3.frac (68177751929907014885101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 22068663097650000000000 ≤ (68177751929907014885101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F02AtanPositive.lo = N3.frac (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70e34fc5a5efab72
  have hBridge10 : q11EdgeS005G020082F02AtanPositive.hi = N3.frac (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed362aa2deda99d2
  have hInt11 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt12 : (1382907441614 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) ≤ (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7664648287368299679866857700338746591558469344608888620832447222440575933394047894867563292931067556919027790123364348842547645091663332460990282677369299234379972118315008 rfl
  have hInt13 : (22644034534402534009981137200243414330178360338243203504908270281082496935024122282461470653044711864777017999593654298806664705164602307310964673969121280751540435903038433 : Int) * 1099511627776 < ((1382907441614 : Int)+1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10339000056060480605205685632213048745633061908627967721325655302088159946831662156990422214861405307410848972578216041708147265910706329332316619064198700765620027881684991 rfl
  have hBridge14 : (rdn q11EdgeS005G020082F02AtanPositive.lo) = N3.frac (1382907441614) 1099511627776 := root129_rdn_cert (1382907441614 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1382907441616 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7666741849779006344632151695197847959859419608818764871516818164783519097204153265207615185354803770303479300628049368937950541354579256944687966814799566805027018856464383 rfl
  have hInt17 : (22644034534418910136845989000944483987883199545301936369803995507855164521822894381019905148745458891744506826477103889296215192829208803900136844890674800576896013414448159 : Int) * 1099511627776 ≤ (1382907441616 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10336906493649773940440391637353947377332111644418091470641284359745216783021556786650370322437669094026397462073531021612744369647790404848618934926768433194972981143535616 rfl
  have hBridge18 : (rup q11EdgeS005G020082F02AtanPositive.hi) = N3.frac (1382907441616) 1099511627776 := root129_rup_cert (1382907441616 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082F02AtanValue.lo = N3.frac (691453720807) (549755813888) := by simp only [q11EdgeS005G020082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082F02AtanValue.hi = N3.frac (86431715101) (68719476736) := by simp only [q11EdgeS005G020082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1382907441614 : Int) * 549755813888 = (691453720807 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082F02AtanPositive.lo) = q11EdgeS005G020082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1382907441616 : Int) * 68719476736 = (86431715101 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082F02AtanPositive.hi) = q11EdgeS005G020082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082F02 : EV := ⟨⟨((1650047080021 : Rat) / 1099511627776), ((825023540013 : Rat) / 549755813888)⟩, ⟨((2444842138251 : Rat) / 2199023255552), ((2444842138253 : Rat) / 2199023255552)⟩, ⟨((691453720807 : Rat) / 549755813888), ((86431715101 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G020082F02AtU_exact : edge q11EdgeS005G020082F02U q11EdgeS005G020082Y = q11EdgeS005G020082F02 := by
  refine q11Edge082_exact q11EdgeS005G020082F02U q11EdgeS005G020082Y q11EdgeS005G020082F02LogArgument q11EdgeS005G020082F02AtanArgument q11EdgeS005G020082F02LogValue q11EdgeS005G020082F02AtanValue q11EdgeS005G020082F02
    q11EdgeS005G020082F02LogArgument_exact q11EdgeS005G020082F02AtanArgument_exact q11EdgeS005G020082F02LogValue_exact q11EdgeS005G020082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F02U = N3.frac (68177751929907014885101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (68177751929907014885101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082F02LogValue.lo = N3.frac (2444842138251) (1099511627776) := by simp only [q11EdgeS005G020082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082F02LogValue.hi = N3.frac (2444842138253) (1099511627776) := by simp only [q11EdgeS005G020082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2444842138251 : Int) * (2199023255552 : Int) = (2444842138251 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) = N3.frac (2444842138251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2444842138253 : Int) * (2199023255552 : Int) = (2444842138253 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) = N3.frac (2444842138253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082F02AtanValue.lo = N3.frac (691453720807) (549755813888) := by simp only [q11EdgeS005G020082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082F02AtanValue.hi = N3.frac (86431715101) (68719476736) := by simp only [q11EdgeS005G020082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2444842138251 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (245818882699 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) - (1 : Rat)) = N3.frac (245818882699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (68177751929907014885101 : Int) * (245818882699 : Int) * (51840304591624631366617126666240000 : Int) = (16759378804339333362017889681767599 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) - (1 : Rat))) = N3.frac (16759378804339333362017889681767599) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (691453720807 : Int) * (20250118981103371627584815104 : Int) = (23842905018915979496568046875 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.lo) = N3.frac (23842905018915979496568046875) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((16759378804339333362017889681767599 : Int) * 20250118981103371627584815104 + (23842905018915979496568046875 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (77797215652764240873232089681767599 : Int) * 51840304591624631366617126666240000 * 20250118981103371627584815104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.lo)) = N3.frac (77797215652764240873232089681767599) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2444842138253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (245818882701 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) - (1 : Rat)) = N3.frac (245818882701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (68177751929907014885101 : Int) * (245818882701 : Int) * (51840304591624631366617126666240000 : Int) = (16759378804475688865877703711537801 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) - (1 : Rat))) = N3.frac (16759378804475688865877703711537801) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2531264872637921453448101888 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (86431715101 : Int) * (2531264872637921453448101888 : Int) = (2980363127368807722832265625 : Int) * 4714848236437740649 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.hi) = N3.frac (2980363127368807722832265625) (2531264872637921453448101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2531264872637921453448101888 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((16759378804475688865877703711537801 : Int) * 2531264872637921453448101888 + (2980363127368807722832265625 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (77797215652988871029482503711537801 : Int) * 51840304591624631366617126666240000 * 2531264872637921453448101888 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.hi)) = N3.frac (77797215652988871029482503711537801) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt79 : (1650047080021 : Int) * 51840304591624631366617126666240000 ≤ (77797215652764240873232089681767599 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (77797215652764240873232089681767599 : Int) * 1099511627776 < ((1650047080021 : Int)+1) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.lo))) = N3.frac (1650047080021) 1099511627776 := root129_rdn_cert (1650047080021 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt83 : ((1650047080026 : Int)-1) * 51840304591624631366617126666240000 < (77797215652988871029482503711537801 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (77797215652988871029482503711537801 : Int) * 1099511627776 ≤ (1650047080026 : Int) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.hi))) = N3.frac (1650047080026) 1099511627776 := root129_rup_cert (1650047080026 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082F02.g.lo = N3.frac (1650047080021) (1099511627776) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1650047080021 : Int) * 1099511627776 = (1650047080021 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.lo))) = q11EdgeS005G020082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082F02.g.hi = N3.frac (825023540013) (549755813888) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1650047080026 : Int) * 549755813888 = (825023540013 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F02AtanValue.hi))) = q11EdgeS005G020082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082F02.l.lo = N3.frac (2444842138251) (2199023255552) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2444842138251 : Int) * 2199023255552 = (2444842138251 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.lo) = q11EdgeS005G020082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082F02.l.hi = N3.frac (2444842138253) (2199023255552) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2444842138253 : Int) * 2199023255552 = (2444842138253 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F02LogValue.hi) = q11EdgeS005G020082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082F02.a.lo = N3.frac (691453720807) (549755813888) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (691453720807 : Int) * 549755813888 = (691453720807 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082F02AtanValue.lo = q11EdgeS005G020082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082F02.a.hi = N3.frac (86431715101) (68719476736) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (86431715101 : Int) * 68719476736 = (86431715101 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082F02AtanValue.hi = q11EdgeS005G020082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082F02_exact : edge (q11EdgeS005G020082X + frequencyEdge 2) q11EdgeS005G020082Y = q11EdgeS005G020082F02 := by
  rw [q11EdgeS005G020082F02U_exact]
  exact q11EdgeS005G020082F02AtU_exact

end Li2Lean.P0.Q11Data
end
