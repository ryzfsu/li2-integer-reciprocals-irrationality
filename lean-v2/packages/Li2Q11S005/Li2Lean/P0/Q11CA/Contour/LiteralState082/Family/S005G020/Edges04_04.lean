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

def q11EdgeS005G020082P04U : Rat := ((-8438531912206270661149 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082P04LogArgument : Rat := ((558234711750902512292795397759426845578000201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082P04AtanArgument : Rat := ((-8438531912206270661149 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082P04U_exact : q11EdgeS005G020082X - pinnedEdge 4 = q11EdgeS005G020082P04U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (24 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (-8438531912206270661149 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 4) = N3.frac (-8438531912206270661149) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P04U = N3.frac (-8438531912206270661149) (23574241182188703245000) := by simp only [q11EdgeS005G020082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-8438531912206270661149 : Int) * 23574241182188703245000 = (-8438531912206270661149 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 4) = q11EdgeS005G020082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P04LogArgument_exact : q11EdgeS005G020082P04U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P04LogArgument := by
  have hBridge1 : q11EdgeS005G020082P04U = N3.frac (-8438531912206270661149) (23574241182188703245000) := by simp only [q11EdgeS005G020082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-8438531912206270661149 : Int) * (-8438531912206270661149 : Int) * (555744847316001828742947680094673530025000000 : Int) = (71208820833323618857272897759426845578000201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04U * q11EdgeS005G020082P04U) = N3.frac (71208820833323618857272897759426845578000201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04U ^ 2) = (q11EdgeS005G020082P04U * q11EdgeS005G020082P04U) := pow_two q11EdgeS005G020082P04U
  have hBridge8 : (q11EdgeS005G020082P04U ^ 2) = N3.frac (71208820833323618857272897759426845578000201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((71208820833323618857272897759426845578000201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (558234711750902512292795397759426845578000201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P04U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P04LogArgument = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (558234711750902512292795397759426845578000201 : Int) * 555744847316001828742947680094673530025000000 = (558234711750902512292795397759426845578000201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P04U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P04AtanArgument_exact : q11EdgeS005G020082P04U / q11EdgeS005G020082Y = q11EdgeS005G020082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P04U = N3.frac (-8438531912206270661149) (23574241182188703245000) := by simp only [q11EdgeS005G020082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-8438531912206270661149 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (-8438531912206270661149 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04U / q11EdgeS005G020082Y) = N3.frac (-8438531912206270661149) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P04AtanArgument = N3.frac (-8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-8438531912206270661149 : Int) * 22068663097650000000000 = (-8438531912206270661149 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P04U / q11EdgeS005G020082Y) = q11EdgeS005G020082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P04LogK : Int := 0
def q11EdgeS005G020082P04LogDown : Rat := ((1104437692157 : Rat) / 1099511627776)
def q11EdgeS005G020082P04LogUp : Rat := ((552218846079 : Rat) / 549755813888)
def q11EdgeS005G020082P04LogY : Rat := ((4926064381 : Rat) / 2203949319933)
theorem q11EdgeS005G020082P04LogK_exact : logRed q11EdgeS005G020082P04LogArgument = q11EdgeS005G020082P04LogK := by
  have hBridge1 : q11EdgeS005G020082P04LogArgument = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-17059729306423858595962649417927621435960199 : Int) * 558234711750902512292795397759426845578000201 + (17136160808171899413104644185861505533347146 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P04LogArgument.num = (558234711750902512292795397759426845578000201 : Int) ∧ q11EdgeS005G020082P04LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-17059729306423858595962649417927621435960199) (17136160808171899413104644185861505533347146) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 558234711750902512292795397759426845578000201 := by decide +kernel
  have hInt6 : (558234711750902512292795397759426845578000201 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 558234711750902512292795397759426845578000201 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (558234711750902512292795397759426845578000201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (558234711750902512292795397759426845578000201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P04LogArgument / pow2z (0 : Int)) = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (558234711750902512292795397759426845578000201 : Int) * 3 ≤ (4 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 555744847316001828742947680094673530025000000 ≤ (558234711750902512292795397759426845578000201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 558234711750902512292795397759426845578000201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P04LogDown_exact : rdn (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK) = q11EdgeS005G020082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogArgument = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (558234711750902512292795397759426845578000201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (558234711750902512292795397759426845578000201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK) = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : (1104437692157 : Int) * 555744847316001828742947680094673530025000000 ≤ (558234711750902512292795397759426845578000201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (558234711750902512292795397759426845578000201 : Int) * 1099511627776 < ((1104437692157 : Int)+1) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK)) = N3.frac (1104437692157) 1099511627776 := root129_rdn_cert (1104437692157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P04LogDown = N3.frac (1104437692157) (1099511627776) := by simp only [q11EdgeS005G020082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1104437692157 : Int) * 1099511627776 = (1104437692157 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK)) = q11EdgeS005G020082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P04LogUp_exact : rup (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK) = q11EdgeS005G020082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogArgument = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (558234711750902512292795397759426845578000201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (558234711750902512292795397759426845578000201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK) = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : ((1104437692158 : Int)-1) * 555744847316001828742947680094673530025000000 < (558234711750902512292795397759426845578000201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (558234711750902512292795397759426845578000201 : Int) * 1099511627776 ≤ (1104437692158 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK)) = N3.frac (1104437692158) 1099511627776 := root129_rup_cert (1104437692158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P04LogUp = N3.frac (552218846079) (549755813888) := by simp only [q11EdgeS005G020082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1104437692158 : Int) * 549755813888 = (552218846079 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P04LogArgument / pow2z q11EdgeS005G020082P04LogK)) = q11EdgeS005G020082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P04LogY_exact : logCoordinate q11EdgeS005G020082P04LogDown = q11EdgeS005G020082P04LogY := by
  have hBridge1 : q11EdgeS005G020082P04LogDown = N3.frac (1104437692157) (1099511627776) := by simp only [q11EdgeS005G020082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1104437692157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (4926064381 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P04LogDown - (1 : Rat)) = N3.frac (4926064381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1104437692157 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2203949319933 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P04LogDown + (1 : Rat)) = N3.frac (2203949319933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4926064381 : Int) * 1099511627776 * (2203949319933 : Int) = (4926064381 : Int) * 1099511627776 * (2203949319933 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P04LogDown - (1 : Rat)) / (q11EdgeS005G020082P04LogDown + (1 : Rat))) = N3.frac (4926064381) (2203949319933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P04LogDown = ((q11EdgeS005G020082P04LogDown - (1 : Rat)) / (q11EdgeS005G020082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P04LogDown = N3.frac (4926064381) (2203949319933) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4926064381 : Int) * 2203949319933 = (4926064381 : Int) * 2203949319933 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P04LogDown = q11EdgeS005G020082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P04LogH0 : Rat := ((49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748 : Rat) / 49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565)
def q11EdgeS005G020082P04LogH1 : Rat := ((3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703 : Rat) / 10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085)
def q11EdgeS005G020082P04LogH2 : Rat := ((420225692961540289502299669881897200757197886419912857027571656602097858528 : Rat) / 2101120967218037354448158749188062237366932168546822593654372351051573939765)
def q11EdgeS005G020082P04LogH3 : Rat := ((86512633513343285466282252857328439241672762253005 : Rat) / 605586081548848677665186094139740982127203584785439)
def q11EdgeS005G020082P04LogH4 : Rat := ((1978945816598408774614364 : Rat) / 17810439551054821700789793)
def q11EdgeS005G020082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P04LogP1 : Rat := ((24266110285756913161 : Rat) / 4857392604833133191124489)
def q11EdgeS005G020082P04LogP2 : Rat := ((588844108400517457707560839303295011921 : Rat) / 23594262917487610818124133537911986316644295511121)
def q11EdgeS005G020082P04LogP3 : Rat := ((14288956075565155435225156927830033011642245772673656792281 : Rat) / 114606598211892946606263204501167031129105391011644868744783946420994942169)
def q11EdgeS005G020082P04LogP4 : Rat := ((346737383998000354404887008479087971072666304042350477084663387694159532110241 : Rat) / 556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641)
def q11EdgeS005G020082P04LogP5 : Rat := ((8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801 : Rat) / 2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449)
def q11EdgeS005G020082P04LogP6 : Rat := ((204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961 : Rat) / 13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561)
theorem q11EdgeS005G020082P04LogH6_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 6 0 = q11EdgeS005G020082P04LogH6 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P04LogH5_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 5 1 = q11EdgeS005G020082P04LogH5 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24266110285756913161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4857392604833133191124489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH6)) = q11EdgeS005G020082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 5 0 q11EdgeS005G020082P04LogH6 q11EdgeS005G020082P04LogH5 q11EdgeS005G020082P04LogH6_exact hBridge32
theorem q11EdgeS005G020082P04LogH4_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 4 2 = q11EdgeS005G020082P04LogH4 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH4 = N3.frac (1978945816598408774614364) (17810439551054821700789793) := by simp only [q11EdgeS005G020082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53431318653164465102369379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24266110285756913161 : Int) * (1 : Int) * (53431318653164465102369379 : Int) = (24266110285756913161 : Int) * 4857392604833133191124489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH5) = N3.frac (24266110285756913161) (53431318653164465102369379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53431318653164465102369379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17810439551054821700789793 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53431318653164465102369379 + (24266110285756913161 : Int) * 9) * (17810439551054821700789793 : Int) = (1978945816598408774614364 : Int) * 9 * 53431318653164465102369379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH5)) = N3.frac (1978945816598408774614364) (17810439551054821700789793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17810439551054821700789793 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17810439551054821700789793 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1978945816598408774614364 : Int) * 17810439551054821700789793 = (1978945816598408774614364 : Int) * 17810439551054821700789793 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH5)) = q11EdgeS005G020082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 4 1 q11EdgeS005G020082P04LogH5 q11EdgeS005G020082P04LogH4 q11EdgeS005G020082P04LogH5_exact hBridge32
theorem q11EdgeS005G020082P04LogH3_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 3 3 = q11EdgeS005G020082P04LogH3 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH3 = N3.frac (86512633513343285466282252857328439241672762253005) (605586081548848677665186094139740982127203584785439) := by simp only [q11EdgeS005G020082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P04LogH4 = N3.frac (1978945816598408774614364) (17810439551054821700789793) := by simp only [q11EdgeS005G020082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17810439551054821700789793 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (86512297364121239666455156305677283161029083540777 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24266110285756913161 : Int) * (1978945816598408774614364 : Int) * (86512297364121239666455156305677283161029083540777 : Int) = (48021317435114261013793093022297234811244604 : Int) * 4857392604833133191124489 * 17810439551054821700789793 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH4) = N3.frac (48021317435114261013793093022297234811244604) (86512297364121239666455156305677283161029083540777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86512297364121239666455156305677283161029083540777 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (605586081548848677665186094139740982127203584785439 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 86512297364121239666455156305677283161029083540777 + (48021317435114261013793093022297234811244604 : Int) * 7) * (605586081548848677665186094139740982127203584785439 : Int) = (86512633513343285466282252857328439241672762253005 : Int) * 7 * 86512297364121239666455156305677283161029083540777 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH4)) = N3.frac (86512633513343285466282252857328439241672762253005) (605586081548848677665186094139740982127203584785439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (605586081548848677665186094139740982127203584785439 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (605586081548848677665186094139740982127203584785439 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86512633513343285466282252857328439241672762253005 : Int) * 605586081548848677665186094139740982127203584785439 = (86512633513343285466282252857328439241672762253005 : Int) * 605586081548848677665186094139740982127203584785439 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH4)) = q11EdgeS005G020082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 3 2 q11EdgeS005G020082P04LogH4 q11EdgeS005G020082P04LogH3 q11EdgeS005G020082P04LogH4_exact hBridge32
theorem q11EdgeS005G020082P04LogH2_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 2 4 = q11EdgeS005G020082P04LogH2 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH2 = N3.frac (420225692961540289502299669881897200757197886419912857027571656602097858528) (2101120967218037354448158749188062237366932168546822593654372351051573939765) := by simp only [q11EdgeS005G020082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P04LogH3 = N3.frac (86512633513343285466282252857328439241672762253005) (605586081548848677665186094139740982127203584785439) := by simp only [q11EdgeS005G020082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (605586081548848677665186094139740982127203584785439 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (420224193443607470889631749837612447473386433709364518730874470210314787953 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24266110285756913161 : Int) * (86512633513343285466282252857328439241672762253005 : Int) * (420224193443607470889631749837612447473386433709364518730874470210314787953 : Int) = (299903586563722533584008856950656762290542109667659339437278356614115 : Int) * 4857392604833133191124489 * 605586081548848677665186094139740982127203584785439 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH3) = N3.frac (299903586563722533584008856950656762290542109667659339437278356614115) (420224193443607470889631749837612447473386433709364518730874470210314787953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (420224193443607470889631749837612447473386433709364518730874470210314787953 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2101120967218037354448158749188062237366932168546822593654372351051573939765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 420224193443607470889631749837612447473386433709364518730874470210314787953 + (299903586563722533584008856950656762290542109667659339437278356614115 : Int) * 5) * (2101120967218037354448158749188062237366932168546822593654372351051573939765 : Int) = (420225692961540289502299669881897200757197886419912857027571656602097858528 : Int) * 5 * 420224193443607470889631749837612447473386433709364518730874470210314787953 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH3)) = N3.frac (420225692961540289502299669881897200757197886419912857027571656602097858528) (2101120967218037354448158749188062237366932168546822593654372351051573939765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2101120967218037354448158749188062237366932168546822593654372351051573939765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2101120967218037354448158749188062237366932168546822593654372351051573939765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (420225692961540289502299669881897200757197886419912857027571656602097858528 : Int) * 2101120967218037354448158749188062237366932168546822593654372351051573939765 = (420225692961540289502299669881897200757197886419912857027571656602097858528 : Int) * 2101120967218037354448158749188062237366932168546822593654372351051573939765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH3)) = q11EdgeS005G020082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 2 3 q11EdgeS005G020082P04LogH3 q11EdgeS005G020082P04LogH2 q11EdgeS005G020082P04LogH3_exact hBridge32
theorem q11EdgeS005G020082P04LogH1_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 1 5 = q11EdgeS005G020082P04LogH1 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH1 = N3.frac (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703) (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085) := by simp only [q11EdgeS005G020082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P04LogH2 = N3.frac (420225692961540289502299669881897200757197886419912857027571656602097858528) (2101120967218037354448158749188062237366932168546822593654372351051573939765) := by simp only [q11EdgeS005G020082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2101120967218037354448158749188062237366932168546822593654372351051573939765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24266110285756913161 : Int) * (420225692961540289502299669881897200757197886419912857027571656602097858528 : Int) * (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) = (10197243010313359286126566462429251158506512726336691454433106318803935324155476169809759287008 : Int) * 4857392604833133191124489 * 2101120967218037354448158749188062237366932168546822593654372351051573939765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH2) = N3.frac (10197243010313359286126566462429251158506512726336691454433106318803935324155476169809759287008) (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 + (10197243010313359286126566462429251158506512726336691454433106318803935324155476169809759287008 : Int) * 3) * (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) = (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703 : Int) * 3 * 10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH2)) = N3.frac (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703) (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703 : Int) * 10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 = (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703 : Int) * 10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH2)) = q11EdgeS005G020082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 1 4 q11EdgeS005G020082P04LogH2 q11EdgeS005G020082P04LogH1 q11EdgeS005G020082P04LogH2_exact hBridge32
theorem q11EdgeS005G020082P04LogH0_exact : hsum (q11EdgeS005G020082P04LogY ^ 2) 0 6 = q11EdgeS005G020082P04LogH0 := by
  have hBridge1 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge8 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P04LogH0 = N3.frac (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748) (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565) := by simp only [q11EdgeS005G020082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P04LogH1 = N3.frac (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703) (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085) := by simp only [q11EdgeS005G020082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24266110285756913161 : Int) * (3402000013251255219109002497126656866544940018219660273173581682890450758391611375369141685860088703 : Int) * (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) = (82553307513701439145332943506729393820589072657047071241809400715189514889781041553817166576885952122181839098928120183 : Int) * 4857392604833133191124489 * 10205969448024734717249149111680583311881344535120801809446381749352395863368861659678915628302405085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH1) = N3.frac (82553307513701439145332943506729393820589072657047071241809400715189514889781041553817166576885952122181839098928120183) (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 + (82553307513701439145332943506729393820589072657047071241809400715189514889781041553817166576885952122181839098928120183 : Int) * 1) * (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) = (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748 : Int) * 1 * 49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH1)) = N3.frac (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748) (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748 : Int) * 49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 = (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748 : Int) * 49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P04LogY ^ 2) * q11EdgeS005G020082P04LogH1)) = q11EdgeS005G020082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 0 5 q11EdgeS005G020082P04LogH1 q11EdgeS005G020082P04LogH0 q11EdgeS005G020082P04LogH1_exact hBridge32
theorem q11EdgeS005G020082P04LogP0_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P04LogP0 := by
  have hBridge1 : q11EdgeS005G020082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P04LogP1_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P04LogP1 := by
  have hBridge1 : q11EdgeS005G020082P04LogP1 = N3.frac (24266110285756913161) (4857392604833133191124489) := by simp only [q11EdgeS005G020082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge10 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (24266110285756913161 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 1 * 4857392604833133191124489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogP0 * (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24266110285756913161 : Int) * 4857392604833133191124489 = (24266110285756913161 : Int) * 4857392604833133191124489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P04LogP0 * (q11EdgeS005G020082P04LogY ^ 2)) = q11EdgeS005G020082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 0 q11EdgeS005G020082P04LogP0 q11EdgeS005G020082P04LogP1 q11EdgeS005G020082P04LogP0_exact hBridge19
theorem q11EdgeS005G020082P04LogP2_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P04LogP2 := by
  have hBridge1 : q11EdgeS005G020082P04LogP2 = N3.frac (588844108400517457707560839303295011921) (23594262917487610818124133537911986316644295511121) := by simp only [q11EdgeS005G020082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P04LogP1 = N3.frac (24266110285756913161) (4857392604833133191124489) := by simp only [q11EdgeS005G020082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge10 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge9.trans hBridge8
  have hInt11 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23594262917487610818124133537911986316644295511121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24266110285756913161 : Int) * (24266110285756913161 : Int) * (23594262917487610818124133537911986316644295511121 : Int) = (588844108400517457707560839303295011921 : Int) * 4857392604833133191124489 * 4857392604833133191124489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogP1 * (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (588844108400517457707560839303295011921) (23594262917487610818124133537911986316644295511121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23594262917487610818124133537911986316644295511121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23594262917487610818124133537911986316644295511121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (588844108400517457707560839303295011921 : Int) * 23594262917487610818124133537911986316644295511121 = (588844108400517457707560839303295011921 : Int) * 23594262917487610818124133537911986316644295511121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P04LogP1 * (q11EdgeS005G020082P04LogY ^ 2)) = q11EdgeS005G020082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 1 q11EdgeS005G020082P04LogP1 q11EdgeS005G020082P04LogP2 q11EdgeS005G020082P04LogP1_exact hBridge19
theorem q11EdgeS005G020082P04LogP3_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P04LogP3 := by
  have hBridge1 : q11EdgeS005G020082P04LogP3 = N3.frac (14288956075565155435225156927830033011642245772673656792281) (114606598211892946606263204501167031129105391011644868744783946420994942169) := by simp only [q11EdgeS005G020082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P04LogP2 = N3.frac (588844108400517457707560839303295011921) (23594262917487610818124133537911986316644295511121) := by simp only [q11EdgeS005G020082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge10 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge9.trans hBridge8
  have hInt11 : (23594262917487610818124133537911986316644295511121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (114606598211892946606263204501167031129105391011644868744783946420994942169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (588844108400517457707560839303295011921 : Int) * (24266110285756913161 : Int) * (114606598211892946606263204501167031129105391011644868744783946420994942169 : Int) = (14288956075565155435225156927830033011642245772673656792281 : Int) * 23594262917487610818124133537911986316644295511121 * 4857392604833133191124489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogP2 * (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (14288956075565155435225156927830033011642245772673656792281) (114606598211892946606263204501167031129105391011644868744783946420994942169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114606598211892946606263204501167031129105391011644868744783946420994942169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (114606598211892946606263204501167031129105391011644868744783946420994942169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14288956075565155435225156927830033011642245772673656792281 : Int) * 114606598211892946606263204501167031129105391011644868744783946420994942169 = (14288956075565155435225156927830033011642245772673656792281 : Int) * 114606598211892946606263204501167031129105391011644868744783946420994942169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P04LogP2 * (q11EdgeS005G020082P04LogY ^ 2)) = q11EdgeS005G020082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 2 q11EdgeS005G020082P04LogP2 q11EdgeS005G020082P04LogP3 q11EdgeS005G020082P04LogP2_exact hBridge19
theorem q11EdgeS005G020082P04LogP4_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P04LogP4 := by
  have hBridge1 : q11EdgeS005G020082P04LogP4 = N3.frac (346737383998000354404887008479087971072666304042350477084663387694159532110241) (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641) := by simp only [q11EdgeS005G020082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P04LogP3 = N3.frac (14288956075565155435225156927830033011642245772673656792281) (114606598211892946606263204501167031129105391011644868744783946420994942169) := by simp only [q11EdgeS005G020082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge10 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge9.trans hBridge8
  have hInt11 : (114606598211892946606263204501167031129105391011644868744783946420994942169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14288956075565155435225156927830033011642245772673656792281 : Int) * (24266110285756913161 : Int) * (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 : Int) = (346737383998000354404887008479087971072666304042350477084663387694159532110241 : Int) * 114606598211892946606263204501167031129105391011644868744783946420994942169 * 4857392604833133191124489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogP3 * (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (346737383998000354404887008479087971072666304042350477084663387694159532110241) (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (346737383998000354404887008479087971072666304042350477084663387694159532110241 : Int) * 556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 = (346737383998000354404887008479087971072666304042350477084663387694159532110241 : Int) * 556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P04LogP3 * (q11EdgeS005G020082P04LogY ^ 2)) = q11EdgeS005G020082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 3 q11EdgeS005G020082P04LogP3 q11EdgeS005G020082P04LogP4 q11EdgeS005G020082P04LogP3_exact hBridge19
theorem q11EdgeS005G020082P04LogP5_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P04LogP5 := by
  have hBridge1 : q11EdgeS005G020082P04LogP5 = N3.frac (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801) (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449) := by simp only [q11EdgeS005G020082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P04LogP4 = N3.frac (346737383998000354404887008479087971072666304042350477084663387694159532110241) (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641) := by simp only [q11EdgeS005G020082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge10 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge9.trans hBridge8
  have hInt11 : (556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (346737383998000354404887008479087971072666304042350477084663387694159532110241 : Int) * (24266110285756913161 : Int) * (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 : Int) = (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801 : Int) * 556689242619530984577226315182577271557164247370225553242529913601039774365574272346122670634676641 * 4857392604833133191124489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogP4 * (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801) (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801 : Int) * 2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 = (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801 : Int) * 2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P04LogP4 * (q11EdgeS005G020082P04LogY ^ 2)) = q11EdgeS005G020082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 4 q11EdgeS005G020082P04LogP4 q11EdgeS005G020082P04LogP5 q11EdgeS005G020082P04LogP4_exact hBridge19
theorem q11EdgeS005G020082P04LogP6_exact : (q11EdgeS005G020082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P04LogP6 := by
  have hBridge1 : q11EdgeS005G020082P04LogP6 = N3.frac (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961) (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561) := by simp only [q11EdgeS005G020082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P04LogP5 = N3.frac (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801) (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449) := by simp only [q11EdgeS005G020082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge10 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge9.trans hBridge8
  have hInt11 : (2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8413967600290320908816870956649002121701950561476706400449689625368197685971661676616528515781801 : Int) * (24266110285756913161 : Int) * (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 : Int) = (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961 : Int) * 2704058210290267675602541905430682887156535854996617702413622214128010959442167137256128722955830514578369774314131691361449 * 4857392604833133191124489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P04LogP5 * (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961) (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961 : Int) * 13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 = (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961 : Int) * 13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P04LogP5 * (q11EdgeS005G020082P04LogY ^ 2)) = q11EdgeS005G020082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04LogY ^ 2) 5 q11EdgeS005G020082P04LogP5 q11EdgeS005G020082P04LogP6 q11EdgeS005G020082P04LogP5_exact hBridge19
def q11EdgeS005G020082P04LogPositive : QI := ⟨((614382785 : Rat) / 137438953472), ((2457531141 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082P04LogPositive_exact : logPos q11EdgeS005G020082P04LogArgument q11EdgeS005G020082P04LogK = q11EdgeS005G020082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P04LogArgument q11EdgeS005G020082P04LogK q11EdgeS005G020082P04LogDown q11EdgeS005G020082P04LogUp q11EdgeS005G020082P04LogY q11EdgeS005G020082P04LogH0 q11EdgeS005G020082P04LogP6 q11EdgeS005G020082P04LogPositive
    q11EdgeS005G020082P04LogDown_exact q11EdgeS005G020082P04LogUp_exact q11EdgeS005G020082P04LogY_exact q11EdgeS005G020082P04LogH0_exact q11EdgeS005G020082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P04LogDown = N3.frac (1104437692157) (1099511627776) := by simp only [q11EdgeS005G020082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P04LogUp = N3.frac (552218846079) (549755813888) := by simp only [q11EdgeS005G020082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P04LogY = N3.frac (4926064381) (2203949319933) := by simp only [q11EdgeS005G020082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P04LogH0 = N3.frac (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748) (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565) := by simp only [q11EdgeS005G020082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P04LogP6 = N3.frac (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961) (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561) := by simp only [q11EdgeS005G020082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1104437692157 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2203949319933 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2203949319933 ≤ (4926064381 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4926064381 : Int) * (49574483075295754420819080265839359660596977930677314924654315735080916112621287297403913738023469653222234710931513269746748 : Int) * (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) = (244207095283701756892920156142731280691915022180552608255059323480509933015232707898109173234873979200772472286741558848528300213382988 : Int) * 2203949319933 * 49574400521988240719379934932895852931203157341604657877583073925680200923106397516362359920856892767270112529092414341626565 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0) = N3.frac (244207095283701756892920156142731280691915022180552608255059323480509933015232707898109173234873979200772472286741558848528300213382988) (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (244207095283701756892920156142731280691915022180552608255059323480509933015232707898109173234873979200772472286741558848528300213382988 : Int) * (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) = (488414190567403513785840312285462561383830044361105216510118646961019866030465415796218346469747958401544944573483117697056600426765976 : Int) * 1 * 109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) = N3.frac (488414190567403513785840312285462561383830044361105216510118646961019866030465415796218346469747958401544944573483117697056600426765976) (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28948152201484880177801567974919308092154122796501188397404702426078349950729073610622139205618707279870827893426789845566445179992150180026399452494270402074413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4926064381 : Int) * (204174265729430368004278950819455110086344814387844560071230600712638325175276487928846382413878922445650326381182961 : Int) * (28948152201484880177801567974919308092154122796501188397404702426078349950729073610622139205618707279870827893426789845566445179992150180026399452494270402074413 : Int) = (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * 2203949319933 * 13134672353702263546377563542398790208794293754672365188037876884427128161906051087177378755905145612203311757388510064882742110575979079879654424561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) = N3.frac (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141) (28948152201484880177801567974919308092154122796501188397404702426078349950729073610622139205618707279870827893426789845566445179992150180026399452494270402074413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2203949319933 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4926064381 : Int) * (4926064381 : Int) * (4857392604833133191124489 : Int) = (24266110285756913161 : Int) * 2203949319933 * 2203949319933 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) = N3.frac (24266110285756913161) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082P04LogY ^ 2) = (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogY) := pow_two q11EdgeS005G020082P04LogY
  have hBridge38 : (q11EdgeS005G020082P04LogY ^ 2) = N3.frac (24266110285756913161) (4857392604833133191124489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4857392604833133191124489 - (24266110285756913161 : Int) * 1) * (4857392604833133191124489 : Int) = (4857368338722847434211328 : Int) * 1 * 4857392604833133191124489 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2)) = N3.frac (4857368338722847434211328) (4857392604833133191124489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28948152201484880177801567974919308092154122796501188397404702426078349950729073610622139205618707279870827893426789845566445179992150180026399452494270402074413 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4857392604833133191124489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (28948007584998003832221052907352592130847286800225871552806376743122184513241669841077929575875214140714814734222393345875427876560143449302394452527593109323776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4857368338722847434211328 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * 4857392604833133191124489 * (28948007584998003832221052907352592130847286800225871552806376743122184513241669841077929575875214140714814734222393345875427876560143449302394452527593109323776 : Int) = (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * 28948152201484880177801567974919308092154122796501188397404702426078349950729073610622139205618707279870827893426789845566445179992150180026399452494270402074413 * (4857368338722847434211328 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))) = N3.frac (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141) (28948007584998003832221052907352592130847286800225871552806376743122184513241669841077929575875214140714814734222393345875427876560143449302394452527593109323776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (28948007584998003832221052907352592130847286800225871552806376743122184513241669841077929575875214140714814734222393345875427876560143449302394452527593109323776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * (14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 : Int) = (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * 1 * 28948007584998003832221052907352592130847286800225871552806376743122184513241669841077929575875214140714814734222393345875427876560143449302394452527593109323776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2)))) = N3.frac (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141) (14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G020082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G020082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((552218846079 : Int) * 1099511627776 - (1104437692157 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082P04LogUp - q11EdgeS005G020082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1104437692157 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1104437692157 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1104437692157 : Int) = (1 : Int) * 1099511627776 * (1104437692157 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082P04LogUp - q11EdgeS005G020082P04LogDown) / q11EdgeS005G020082P04LogDown) = N3.frac (1) (1104437692157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((488414190567403513785840312285462561383830044361105216510118646961019866030465415796218346469747958401544944573483117697056600426765976 : Int) * 14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 - (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * 109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145) * (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) = (3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437 : Int) * 109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 * 14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) = N3.frac (3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437) (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437 : Int) * 1 + (0 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) * (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) = (3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogK : Rat) * L2.lo)) = N3.frac (3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437) (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((488414190567403513785840312285462561383830044361105216510118646961019866030465415796218346469747958401544944573483117697056600426765976 : Int) * 14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 + (1005775577926575919245600595219768579624777024640017406731503885007760870181425089013066626829713759906179481167370012826212141 : Int) * 109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145) * (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) = (3558611438167579540826006210499572530228041269925757287323044511989312102183395074508390463952765679875713486082780036143835223491823939110468039238345217931947 : Int) * 109259466316522143346500506288801605058041183258491981896244346944214543408923143631988383387571524517040470949409609265936923864796820145 * 14474003792499001916110526453676296065423643400112935776403188371561092256620834920538964787937607070357407367111196672937713938280071724651197226263796554661888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) = N3.frac (3558611438167579540826006210499572530228041269925757287323044511989312102183395074508390463952765679875713486082780036143835223491823939110468039238345217931947) (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1104437692157 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3558611438167579540826006210499572530228041269925757287323044511989312102183395074508390463952765679875713486082780036143835223491823939110468039238345217931947 : Int) * 1104437692157 + (1 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) * (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) = (3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 * 1104437692157 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogUp - q11EdgeS005G020082P04LogDown) / q11EdgeS005G020082P04LogDown)) = N3.frac (3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067) (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067 : Int) * 1 + (0 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) * (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Int) = (3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogUp - q11EdgeS005G020082P04LogDown) / q11EdgeS005G020082P04LogDown)) + ((q11EdgeS005G020082P04LogK : Rat) * L2.hi)) = N3.frac (3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067) (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Nat) := by decide +kernel
  have hInt113 : (4915062280 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 ≤ (3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3558611438167579540826006210499461894914469346574640271257570337445553376710684672593649998525414826179993529322988598814883954978234259367539628536934334596437 : Int) * 1099511627776 < ((4915062280 : Int)+1) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogK : Rat) * L2.lo))) = N3.frac (4915062280) 1099511627776 := root129_rdn_cert (4915062280 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 : Nat) := by decide +kernel
  have hInt117 : ((4915062282 : Int)-1) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 < (3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (3558611438888371862783704038543927608204891535151887305498582344728015772481423619044296649901285256607662630138922398925765221272822576880417635205171168017067 : Int) * 1099511627776 ≤ (4915062282 : Int) * 796070208587445105386078954952196283598300387006211467702175360435860074114145920629643063336568388869657405191115817011574266605403944855815847444508810506403840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogUp - q11EdgeS005G020082P04LogDown) / q11EdgeS005G020082P04LogDown)) + ((q11EdgeS005G020082P04LogK : Rat) * L2.hi))) = N3.frac (4915062282) 1099511627776 := root129_rup_cert (4915062282 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082P04LogPositive.lo = N3.frac (614382785) (137438953472) := by simp only [q11EdgeS005G020082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082P04LogPositive.hi = N3.frac (2457531141) (549755813888) := by simp only [q11EdgeS005G020082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (4915062280 : Int) * 137438953472 = (614382785 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogK : Rat) * L2.lo))) = q11EdgeS005G020082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (4915062282 : Int) * 549755813888 = (2457531141 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P04LogY * q11EdgeS005G020082P04LogP6) / ((1 : Rat) - (q11EdgeS005G020082P04LogY ^ 2))))) + ((q11EdgeS005G020082P04LogUp - q11EdgeS005G020082P04LogDown) / q11EdgeS005G020082P04LogDown)) + ((q11EdgeS005G020082P04LogK : Rat) * L2.hi))) = q11EdgeS005G020082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082P04LogValue : QI := ⟨((614382785 : Rat) / 137438953472), ((2457531141 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082P04LogValue_exact : logI q11EdgeS005G020082P04LogArgument = q11EdgeS005G020082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P04LogArgument q11EdgeS005G020082P04LogK q11EdgeS005G020082P04LogPositive q11EdgeS005G020082P04LogValue q11EdgeS005G020082P04LogK_exact q11EdgeS005G020082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P04LogArgument = N3.frac (558234711750902512292795397759426845578000201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (558234711750902512292795397759426845578000201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P04LogPositive.lo = N3.frac (614382785) (137438953472) := by simp only [q11EdgeS005G020082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P04LogPositive.hi = N3.frac (2457531141) (549755813888) := by simp only [q11EdgeS005G020082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P04LogValue.lo = N3.frac (614382785) (137438953472) := by simp only [q11EdgeS005G020082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P04LogValue.hi = N3.frac (2457531141) (549755813888) := by simp only [q11EdgeS005G020082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (614382785 : Int) * 137438953472 = (614382785 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P04LogPositive.lo = q11EdgeS005G020082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2457531141 : Int) * 549755813888 = (2457531141 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P04LogPositive.hi = q11EdgeS005G020082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P04AtanMagnitude : Rat := ((8438531912206270661149 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P04AtanReduced : Rat := ((8438531912206270661149 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082P04AtanRatio : Rat := ((-5191599273237458677702 : Rat) / 52575858107506270661149)
def q11EdgeS005G020082P04AtanDown : Rat := ((-6785699717 : Rat) / 68719476736)
def q11EdgeS005G020082P04AtanUp : Rat := ((-108571195471 : Rat) / 1099511627776)
def q11EdgeS005G020082P04AtanIndex : Nat := 2
theorem q11EdgeS005G020082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P04AtanArgument = q11EdgeS005G020082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P04AtanArgument = N3.frac (-8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-8438531912206270661149 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P04AtanArgument) = N3.frac (8438531912206270661149) (22068663097650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-8438531912206270661149) (22068663097650000000000))
  have hBridge8 : q11EdgeS005G020082P04AtanMagnitude = N3.frac (8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8438531912206270661149 : Int) * 22068663097650000000000 = (8438531912206270661149 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P04AtanArgument) = q11EdgeS005G020082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P04AtanMagnitude = q11EdgeS005G020082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P04AtanMagnitude = N3.frac (8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8438531912206270661149 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P04AtanReduced = N3.frac (8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8438531912206270661149 : Int) * 22068663097650000000000 = (8438531912206270661149 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P04AtanMagnitude = q11EdgeS005G020082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P04AtanIndex_exact : atIdx q11EdgeS005G020082P04AtanReduced = q11EdgeS005G020082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P04AtanReduced = N3.frac (8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 22068663097650000000000 ≤ (8438531912206270661149 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 22068663097650000000000 ≤ (8438531912206270661149 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (8438531912206270661149 : Int) * 8 < (5 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G020082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G020082P04AtanIndex]
theorem q11EdgeS005G020082P04AtanRatio_exact : (q11EdgeS005G020082P04AtanReduced - (q11EdgeS005G020082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P04AtanReduced * ((q11EdgeS005G020082P04AtanIndex : Rat) / 4)) = q11EdgeS005G020082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P04AtanReduced = N3.frac (8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G020082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8438531912206270661149 : Int) * 2 - (1 : Int) * 22068663097650000000000) * (22068663097650000000000 : Int) = (-2595799636618729338851 : Int) * 22068663097650000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P04AtanReduced - ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2595799636618729338851) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8438531912206270661149 : Int) * (1 : Int) * (44137326195300000000000 : Int) = (8438531912206270661149 : Int) * 22068663097650000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P04AtanReduced * ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (8438531912206270661149) (44137326195300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 44137326195300000000000 + (8438531912206270661149 : Int) * 1) * (44137326195300000000000 : Int) = (52575858107506270661149 : Int) * 1 * 44137326195300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P04AtanReduced * ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (52575858107506270661149) (44137326195300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52575858107506270661149 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52575858107506270661149 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2595799636618729338851 : Int) * 44137326195300000000000 * (52575858107506270661149 : Int) = (-5191599273237458677702 : Int) * 22068663097650000000000 * (52575858107506270661149 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P04AtanReduced - ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P04AtanReduced * ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5191599273237458677702) (52575858107506270661149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P04AtanRatio = N3.frac (-5191599273237458677702) (52575858107506270661149) := by simp only [q11EdgeS005G020082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (52575858107506270661149 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (52575858107506270661149 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5191599273237458677702 : Int) * 52575858107506270661149 = (-5191599273237458677702 : Int) * 52575858107506270661149 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P04AtanReduced - ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P04AtanReduced * ((q11EdgeS005G020082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P04AtanDown_exact : rdn q11EdgeS005G020082P04AtanRatio = q11EdgeS005G020082P04AtanDown := by
  have hBridge1 : q11EdgeS005G020082P04AtanRatio = N3.frac (-5191599273237458677702) (52575858107506270661149) := by simp only [q11EdgeS005G020082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (52575858107506270661149 : Nat) := by decide +kernel
  have hInt3 : (-108571195472 : Int) * 52575858107506270661149 ≤ (-5191599273237458677702 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5191599273237458677702 : Int) * 1099511627776 < ((-108571195472 : Int)+1) * 52575858107506270661149 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P04AtanRatio) = N3.frac (-108571195472) 1099511627776 := root129_rdn_cert (-108571195472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-108571195472 : Int) * 68719476736 = (-6785699717 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P04AtanRatio) = q11EdgeS005G020082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P04AtanUp_exact : rup q11EdgeS005G020082P04AtanRatio = q11EdgeS005G020082P04AtanUp := by
  have hBridge1 : q11EdgeS005G020082P04AtanRatio = N3.frac (-5191599273237458677702) (52575858107506270661149) := by simp only [q11EdgeS005G020082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (52575858107506270661149 : Nat) := by decide +kernel
  have hInt3 : ((-108571195471 : Int)-1) * 52575858107506270661149 < (-5191599273237458677702 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5191599273237458677702 : Int) * 1099511627776 ≤ (-108571195471 : Int) * 52575858107506270661149 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P04AtanRatio) = N3.frac (-108571195471) 1099511627776 := root129_rup_cert (-108571195471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P04AtanUp = N3.frac (-108571195471) (1099511627776) := by simp only [q11EdgeS005G020082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-108571195471 : Int) * 1099511627776 = (-108571195471 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P04AtanRatio) = q11EdgeS005G020082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P04AtanH0 : Rat := ((8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS005G020082P04AtanH1 : Rat := ((571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS005G020082P04AtanH2 : Rat := ((72476949475932103074856617288048642843099555982989787879632663456493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS005G020082P04AtanH3 : Rat := ((2191164100656825879428545164457490835716461519 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G020082P04AtanH4 : Rat := ((51531619825722452429855 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G020082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P04AtanP1 : Rat := ((46045720649293880089 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G020082P04AtanP2 : Rat := ((2120208390112808822165880881028710647921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G020082P04AtanP3 : Rat := ((97626523249423495652577769163556108488902274517495271144969 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G020082P04AtanP4 : Rat := ((4495283617504748522456963061753781630798738973812510774267256898106043621622241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G020082P04AtanP5 : Rat := ((206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G020082P04AtanP6 : Rat := ((9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G020082P04AtanH6_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 6 0 = q11EdgeS005G020082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P04AtanH5_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 5 1 = q11EdgeS005G020082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-46045720649293880089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH6)) = q11EdgeS005G020082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P04AtanDown ^ 2) 5 0 q11EdgeS005G020082P04AtanH6 q11EdgeS005G020082P04AtanH5 q11EdgeS005G020082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c4e4bbb6a0475ef : q11EdgeS005G020082P04AtanH4 = N3.frac (51531619825722452429855) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanH4_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 4 2 = q11EdgeS005G020082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH4 = N3.frac (51531619825722452429855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6c4e4bbb6a0475ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46045720649293880089 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-46045720649293880089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH5) = N3.frac (-46045720649293880089) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-46045720649293880089 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51531619825722452429855 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH5)) = N3.frac (51531619825722452429855) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51531619825722452429855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51531619825722452429855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH5)) = q11EdgeS005G020082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P04AtanDown ^ 2) 4 1 q11EdgeS005G020082P04AtanH5 q11EdgeS005G020082P04AtanH4 q11EdgeS005G020082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95ca6d025b5ac6e0 : q11EdgeS005G020082P04AtanH3 = N3.frac (2191164100656825879428545164457490835716461519) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanH3_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 3 3 = q11EdgeS005G020082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH3 = N3.frac (2191164100656825879428545164457490835716461519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_95ca6d025b5ac6e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P04AtanH4 = N3.frac (51531619825722452429855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6c4e4bbb6a0475ef
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-46045720649293880089 : Int) * (51531619825722452429855 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2372810571100830226212992076385279053657095 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH4) = N3.frac (-2372810571100830226212992076385279053657095) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2372810571100830226212992076385279053657095 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2191164100656825879428545164457490835716461519 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH4)) = N3.frac (2191164100656825879428545164457490835716461519) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2191164100656825879428545164457490835716461519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2191164100656825879428545164457490835716461519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH4)) = q11EdgeS005G020082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P04AtanDown ^ 2) 3 2 q11EdgeS005G020082P04AtanH4 q11EdgeS005G020082P04AtanH3 q11EdgeS005G020082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79ea09f58332b083 : q11EdgeS005G020082P04AtanH2 = N3.frac (72476949475932103074856617288048642843099555982989787879632663456493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanH2_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 2 4 = q11EdgeS005G020082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH2 = N3.frac (72476949475932103074856617288048642843099555982989787879632663456493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_79ea09f58332b083
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P04AtanH3 = N3.frac (2191164100656825879428545164457490835716461519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_95ca6d025b5ac6e0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46045720649293880089 : Int) * (2191164100656825879428545164457490835716461519 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-100893730075605461360115179346993350778949025918149243920968795191 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH3) = N3.frac (-100893730075605461360115179346993350778949025918149243920968795191) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-100893730075605461360115179346993350778949025918149243920968795191 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72476949475932103074856617288048642843099555982989787879632663456493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH3)) = N3.frac (72476949475932103074856617288048642843099555982989787879632663456493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72476949475932103074856617288048642843099555982989787879632663456493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72476949475932103074856617288048642843099555982989787879632663456493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH3)) = q11EdgeS005G020082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P04AtanDown ^ 2) 2 3 q11EdgeS005G020082P04AtanH3 q11EdgeS005G020082P04AtanH2 q11EdgeS005G020082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_336bab455ae261a8 : q11EdgeS005G020082P04AtanH1 = N3.frac (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanH1_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 1 5 = q11EdgeS005G020082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH1 = N3.frac (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_336bab455ae261a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P04AtanH2 = N3.frac (72476949475932103074856617288048642843099555982989787879632663456493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_79ea09f58332b083
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-46045720649293880089 : Int) * (72476949475932103074856617288048642843099555982989787879632663456493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3337253369081756099438357165184187811027785965883743679073473179601665011647858210467877 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH2) = N3.frac (-3337253369081756099438357165184187811027785965883743679073473179601665011647858210467877) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3337253369081756099438357165184187811027785965883743679073473179601665011647858210467877 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH2)) = N3.frac (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH2)) = q11EdgeS005G020082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P04AtanDown ^ 2) 1 4 q11EdgeS005G020082P04AtanH2 q11EdgeS005G020082P04AtanH1 q11EdgeS005G020082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c39870a6b55c4cff : q11EdgeS005G020082P04AtanH0 = N3.frac (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanH0_exact : hsum (-q11EdgeS005G020082P04AtanDown ^ 2) 0 6 = q11EdgeS005G020082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge8 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (-46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P04AtanH0 = N3.frac (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c39870a6b55c4cff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P04AtanH1 = N3.frac (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_336bab455ae261a8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-46045720649293880089 : Int) * (571071084684221815590028139444393882504999068205052869964662420131997554037828190530211803 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-26295379636258926519802354462967117840082138325316786969777586306661153498460465672739699133740347748854490467 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH1) = N3.frac (-26295379636258926519802354462967117840082138325316786969777586306661153498460465672739699133740347748854490467) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-26295379636258926519802354462967117840082138325316786969777586306661153498460465672739699133740347748854490467 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH1)) = N3.frac (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P04AtanDown ^ 2)) * q11EdgeS005G020082P04AtanH1)) = q11EdgeS005G020082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P04AtanDown ^ 2) 0 5 q11EdgeS005G020082P04AtanH1 q11EdgeS005G020082P04AtanH0 q11EdgeS005G020082P04AtanH1_exact hBridge33
theorem q11EdgeS005G020082P04AtanP0_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f49aeab2dbead70 : q11EdgeS005G020082P04AtanP1 = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanP1_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP1 = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0f49aeab2dbead70
  have hBridge2 : q11EdgeS005G020082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge10 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46045720649293880089 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P04AtanP0 * (q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46045720649293880089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (46045720649293880089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P04AtanP0 * (q11EdgeS005G020082P04AtanDown ^ 2)) = q11EdgeS005G020082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04AtanDown ^ 2) 0 q11EdgeS005G020082P04AtanP0 q11EdgeS005G020082P04AtanP1 q11EdgeS005G020082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_897ff9785134a105 : q11EdgeS005G020082P04AtanP2 = N3.frac (2120208390112808822165880881028710647921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanP2_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP2 = N3.frac (2120208390112808822165880881028710647921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_897ff9785134a105
  have hBridge2 : q11EdgeS005G020082P04AtanP1 = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0f49aeab2dbead70
  have hBridge3 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge10 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46045720649293880089 : Int) * (46045720649293880089 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2120208390112808822165880881028710647921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P04AtanP1 * (q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (2120208390112808822165880881028710647921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2120208390112808822165880881028710647921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2120208390112808822165880881028710647921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P04AtanP1 * (q11EdgeS005G020082P04AtanDown ^ 2)) = q11EdgeS005G020082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04AtanDown ^ 2) 1 q11EdgeS005G020082P04AtanP1 q11EdgeS005G020082P04AtanP2 q11EdgeS005G020082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e42ad72344e4069a : q11EdgeS005G020082P04AtanP3 = N3.frac (97626523249423495652577769163556108488902274517495271144969) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanP3_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP3 = N3.frac (97626523249423495652577769163556108488902274517495271144969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e42ad72344e4069a
  have hBridge2 : q11EdgeS005G020082P04AtanP2 = N3.frac (2120208390112808822165880881028710647921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_897ff9785134a105
  have hBridge3 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge10 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2120208390112808822165880881028710647921 : Int) * (46045720649293880089 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (97626523249423495652577769163556108488902274517495271144969 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P04AtanP2 * (q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (97626523249423495652577769163556108488902274517495271144969) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97626523249423495652577769163556108488902274517495271144969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (97626523249423495652577769163556108488902274517495271144969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P04AtanP2 * (q11EdgeS005G020082P04AtanDown ^ 2)) = q11EdgeS005G020082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04AtanDown ^ 2) 2 q11EdgeS005G020082P04AtanP2 q11EdgeS005G020082P04AtanP3 q11EdgeS005G020082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80a1cc5a3d30471e : q11EdgeS005G020082P04AtanP4 = N3.frac (4495283617504748522456963061753781630798738973812510774267256898106043621622241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanP4_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP4 = N3.frac (4495283617504748522456963061753781630798738973812510774267256898106043621622241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_80a1cc5a3d30471e
  have hBridge2 : q11EdgeS005G020082P04AtanP3 = N3.frac (97626523249423495652577769163556108488902274517495271144969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e42ad72344e4069a
  have hBridge3 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge10 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97626523249423495652577769163556108488902274517495271144969 : Int) * (46045720649293880089 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4495283617504748522456963061753781630798738973812510774267256898106043621622241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P04AtanP3 * (q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (4495283617504748522456963061753781630798738973812510774267256898106043621622241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4495283617504748522456963061753781630798738973812510774267256898106043621622241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4495283617504748522456963061753781630798738973812510774267256898106043621622241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P04AtanP3 * (q11EdgeS005G020082P04AtanDown ^ 2)) = q11EdgeS005G020082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04AtanDown ^ 2) 3 q11EdgeS005G020082P04AtanP3 q11EdgeS005G020082P04AtanP4 q11EdgeS005G020082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_33d107e98d9c7eeb : q11EdgeS005G020082P04AtanP5 = N3.frac (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanP5_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP5 = N3.frac (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_33d107e98d9c7eeb
  have hBridge2 : q11EdgeS005G020082P04AtanP4 = N3.frac (4495283617504748522456963061753781630798738973812510774267256898106043621622241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_80a1cc5a3d30471e
  have hBridge3 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge10 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4495283617504748522456963061753781630798738973812510774267256898106043621622241 : Int) * (46045720649293880089 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P04AtanP4 * (q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P04AtanP4 * (q11EdgeS005G020082P04AtanDown ^ 2)) = q11EdgeS005G020082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04AtanDown ^ 2) 4 q11EdgeS005G020082P04AtanP4 q11EdgeS005G020082P04AtanP5 q11EdgeS005G020082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b73944b40eac49c7 : q11EdgeS005G020082P04AtanP6 = N3.frac (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanP6_exact : (q11EdgeS005G020082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P04AtanP6 = N3.frac (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b73944b40eac49c7
  have hBridge2 : q11EdgeS005G020082P04AtanP5 = N3.frac (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_33d107e98d9c7eeb
  have hBridge3 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6785699717 : Int) * (-6785699717 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46045720649293880089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P04AtanDown ^ 2) = (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanDown) := pow_two q11EdgeS005G020082P04AtanDown
  have hBridge10 : (q11EdgeS005G020082P04AtanDown ^ 2) = N3.frac (46045720649293880089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206988573690970891245641361720128635794364303371385496163924598133364262146827233322314635509459449 : Int) * (46045720649293880089 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P04AtanP5 * (q11EdgeS005G020082P04AtanDown ^ 2)) = N3.frac (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P04AtanP5 * (q11EdgeS005G020082P04AtanDown ^ 2)) = q11EdgeS005G020082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P04AtanDown ^ 2) 5 q11EdgeS005G020082P04AtanP5 q11EdgeS005G020082P04AtanP6 q11EdgeS005G020082P04AtanP5_exact hBridge19
def q11EdgeS005G020082P04AtanSeries : QI := ⟨((-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373 : Rat) / (45045 * 2 ^ 468)), ((-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS005G020082P04AtanShifted : QI := ⟨((1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Rat) / (4295825958251953125 * 2 ^ 468)), ((239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS005G020082P04AtanPositive : QI := ⟨((1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Rat) / (4295825958251953125 * 2 ^ 468)), ((239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS005G020082P04AtanValue : QI := ⟨((-200782784157 : Rat) / 549755813888), ((-401565568311 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_987cfa18920406e5 : q11EdgeS005G020082P04AtanSeries.lo = N3.frac (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5c5096150ffc361 : q11EdgeS005G020082P04AtanSeries.hi = N3.frac (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanSeries_exact : atser q11EdgeS005G020082P04AtanRatio = q11EdgeS005G020082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P04AtanRatio q11EdgeS005G020082P04AtanDown q11EdgeS005G020082P04AtanUp q11EdgeS005G020082P04AtanH0 q11EdgeS005G020082P04AtanP6 q11EdgeS005G020082P04AtanSeries
    q11EdgeS005G020082P04AtanDown_exact q11EdgeS005G020082P04AtanUp_exact q11EdgeS005G020082P04AtanH0_exact q11EdgeS005G020082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P04AtanDown = N3.frac (-6785699717) (68719476736) := by simp only [q11EdgeS005G020082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P04AtanUp = N3.frac (-108571195471) (1099511627776) := by simp only [q11EdgeS005G020082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P04AtanH0 = N3.frac (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c39870a6b55c4cff
  have hBridge7 : q11EdgeS005G020082P04AtanP6 = N3.frac (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b73944b40eac49c7
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-6785699717 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6785699717 : Int) * (8111404669675073208117247913412085682016657893642011565030985630052443118523657790928977330269483208256800201373 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-55041556371486622750275491268859230316840187458172413976141486286077929964524582129711606637109047740004421189782309111441 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanH0) = N3.frac (-55041556371486622750275491268859230316840187458172413976141486286077929964524582129711606637109047740004421189782309111441) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082P04AtanDown) = N3.frac (6785699717) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6785699717) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6785699717 : Int) * (9530938041770226332345647364620683688377153518155001823627538926814440980861534130453972803149211176416984904214010961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) = N3.frac (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) / (13 : Rat)) = N3.frac (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-55041556371486622750275491268859230316840187458172413976141486286077929964524582129711606637109047740004421189782309111441 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanH0) - (((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) / (13 : Rat))) = N3.frac (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-55041556371486622750275491268859230316840187458172413976141486286077929964524582129711606637109047740004421189782309111441 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (64674083572784759002423807268288369116567366817409950236723874809091235875345314565207364331855298988585971538518286285492598037 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3379043212657727624222000459091227479643071897048320861591503031554530406459407695473181331136010102307084067140351275402686736831539440353248963 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanH0) + (((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) / (13 : Rat))) = N3.frac (-3379043212657727624222000459091227479643071897048320861591503031554530406459407695473181331136010102307084067140351275402686736831539440353248963) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-108571195471 : Int) * 68719476736 - (-6785699717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082P04AtanUp - q11EdgeS005G020082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3379043212657727624222000459091227479643071897048320861591503031554530406459407695473181331136010102307084067140351275402686736831539440353248963 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanH0) + (((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P04AtanUp - q11EdgeS005G020082P04AtanDown)) = N3.frac (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082P04AtanSeries.lo = N3.frac (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_987cfa18920406e5
  have hBridge53 : q11EdgeS005G020082P04AtanSeries.hi = N3.frac (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c5c5096150ffc361
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanH0) - (((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) / (13 : Rat))) = q11EdgeS005G020082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082P04AtanDown * q11EdgeS005G020082P04AtanH0) + (((-q11EdgeS005G020082P04AtanDown) * q11EdgeS005G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P04AtanUp - q11EdgeS005G020082P04AtanDown)) = q11EdgeS005G020082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_94fde73c1fbe0658 : q11EdgeS005G020082P04AtanShifted.lo = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b970280944650b9b : q11EdgeS005G020082P04AtanShifted.hi = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanShifted_exact : atanS q11EdgeS005G020082P04AtanReduced = q11EdgeS005G020082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P04AtanReduced q11EdgeS005G020082P04AtanRatio q11EdgeS005G020082P04AtanIndex q11EdgeS005G020082P04AtanSeries q11EdgeS005G020082P04AtanShifted
    q11EdgeS005G020082P04AtanIndex_exact q11EdgeS005G020082P04AtanRatio_exact q11EdgeS005G020082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P04AtanSeries.lo = N3.frac (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_987cfa18920406e5
  have hBridge9 : q11EdgeS005G020082P04AtanSeries.hi = N3.frac (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c5c5096150ffc361
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3379043212658175815621159857471114276627441135446298673443547682509670902911834697737797474165946989341903824362342176185448668555497904057645373 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G020082P04AtanSeries.lo) = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3379043212626503897629082432753800062911890595692997284576427117147391843282211291270655229588551190526343825316502028628247630858280405118453443 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G020082P04AtanSeries.hi) = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P04AtanShifted.lo = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94fde73c1fbe0658
  have hBridge21 : q11EdgeS005G020082P04AtanShifted.hi = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b970280944650b9b
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G020082P04AtanSeries.lo) = q11EdgeS005G020082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G020082P04AtanSeries.hi) = q11EdgeS005G020082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dbdfd051d9dd5304 : q11EdgeS005G020082P04AtanPositive.lo = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e3036399132a8ff : q11EdgeS005G020082P04AtanPositive.hi = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P04AtanPositive_exact : atanP q11EdgeS005G020082P04AtanMagnitude = q11EdgeS005G020082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P04AtanMagnitude q11EdgeS005G020082P04AtanReduced q11EdgeS005G020082P04AtanShifted q11EdgeS005G020082P04AtanPositive
    q11EdgeS005G020082P04AtanReduced_exact q11EdgeS005G020082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P04AtanMagnitude = N3.frac (8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8438531912206270661149 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P04AtanShifted.lo = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94fde73c1fbe0658
  have hBridge10 : q11EdgeS005G020082P04AtanShifted.hi = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b970280944650b9b
  have hBridge11 : q11EdgeS005G020082P04AtanPositive.lo = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dbdfd051d9dd5304
  have hBridge12 : q11EdgeS005G020082P04AtanPositive.hi = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e3036399132a8ff
  have hInt13 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P04AtanShifted.lo = q11EdgeS005G020082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P04AtanShifted.hi = q11EdgeS005G020082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P04AtanValue_exact : atanI q11EdgeS005G020082P04AtanArgument = q11EdgeS005G020082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P04AtanArgument q11EdgeS005G020082P04AtanMagnitude q11EdgeS005G020082P04AtanPositive q11EdgeS005G020082P04AtanValue
    q11EdgeS005G020082P04AtanMagnitude_exact q11EdgeS005G020082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P04AtanArgument = N3.frac (-8438531912206270661149) (22068663097650000000000) := by simp only [q11EdgeS005G020082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-8438531912206270661149 : Int) * 1 < (0 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P04AtanPositive.lo = N3.frac (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dbdfd051d9dd5304
  have hBridge10 : q11EdgeS005G020082P04AtanPositive.hi = N3.frac (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e3036399132a8ff
  have hBridge11 : (-q11EdgeS005G020082P04AtanPositive.hi) = N3.frac (-239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-401565568314 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (-239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 652863112761536986231533336482031951724312093291817815055499112747237338110680233320188311964374748585172679009182869290728266093534101147942810928881822859264 rfl
  have hInt14 : (-239150495798777603810611243507024951451735451681756489237392183003288156671465791208856893695378384122739932054814582262752566322787318327584352603878557773961 : Int) * 1099511627776 < ((-401565568314 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1945893956375261464352482044271333274883408551387025452095407694600596550679955804377205623654847628518276705902330409593056513684842442457189071118177140735 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P04AtanPositive.hi)) = N3.frac (-401565568314) 1099511627776 := root129_rdn_cert (-401565568314 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P04AtanPositive.lo) = N3.frac (-1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-401565568311 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (-1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37266808274470808531042466848990794595830473106629510143659894892545216214730571717514462197013160097913587915922625166694011166824413054236699421928243331071 rfl
  have hInt19 : (-1195752478990867549575745247689474438028831391427690638007516946578357508747607965094607642258652201232449849134550412834761843790811462142564236568405033995603 : Int) * 1099511627776 ≤ (-401565568311 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3236778225315090429948386625782525630400147036109394692394312707316644457092070373905313125743134820970541190659503373334912601869270304897763300578071756668928 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P04AtanPositive.lo)) = N3.frac (-401565568311) 1099511627776 := root129_rup_cert (-401565568311 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P04AtanValue.lo = N3.frac (-200782784157) (549755813888) := by simp only [q11EdgeS005G020082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P04AtanValue.hi = N3.frac (-401565568311) (1099511627776) := by simp only [q11EdgeS005G020082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-401565568314 : Int) * 549755813888 = (-200782784157 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P04AtanPositive.hi)) = q11EdgeS005G020082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-401565568311 : Int) * 1099511627776 = (-401565568311 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P04AtanPositive.lo)) = q11EdgeS005G020082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P04 : EV := ⟨⟨((1048577667 : Rat) / 68719476736), ((4194310669 : Rat) / 274877906944)⟩, ⟨((614382785 : Rat) / 274877906944), ((2457531141 : Rat) / 1099511627776)⟩, ⟨((-200782784157 : Rat) / 549755813888), ((-401565568311 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082P04AtU_exact : edge q11EdgeS005G020082P04U q11EdgeS005G020082Y = q11EdgeS005G020082P04 := by
  refine q11Edge082_exact q11EdgeS005G020082P04U q11EdgeS005G020082Y q11EdgeS005G020082P04LogArgument q11EdgeS005G020082P04AtanArgument q11EdgeS005G020082P04LogValue q11EdgeS005G020082P04AtanValue q11EdgeS005G020082P04
    q11EdgeS005G020082P04LogArgument_exact q11EdgeS005G020082P04AtanArgument_exact q11EdgeS005G020082P04LogValue_exact q11EdgeS005G020082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P04U = N3.frac (-8438531912206270661149) (23574241182188703245000) := by simp only [q11EdgeS005G020082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-8438531912206270661149 : Int) * 1 < (0 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P04LogValue.lo = N3.frac (614382785) (137438953472) := by simp only [q11EdgeS005G020082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P04LogValue.hi = N3.frac (2457531141) (549755813888) := by simp only [q11EdgeS005G020082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (614382785 : Int) * (274877906944 : Int) = (614382785 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) = N3.frac (614382785) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2457531141 : Int) * (1099511627776 : Int) = (2457531141 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) = N3.frac (2457531141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P04AtanValue.lo = N3.frac (-200782784157) (549755813888) := by simp only [q11EdgeS005G020082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P04AtanValue.hi = N3.frac (-401565568311) (1099511627776) := by simp only [q11EdgeS005G020082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2457531141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1097054096635 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1097054096635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5184030459162463136661712666624000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-8438531912206270661149 : Int) * (-1097054096635 : Int) * (5184030459162463136661712666624000 : Int) = (1851505200774213877989824077226723 : Int) * 23574241182188703245000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) - (1 : Rat))) = N3.frac (1851505200774213877989824077226723) (5184030459162463136661712666624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-200782784157 : Int) * (20250118981103371627584815104 : Int) = (-6923449405264079631142265625 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.lo) = N3.frac (-6923449405264079631142265625) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5184030459162463136661712666624000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5184030459162463136661712666624000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1851505200774213877989824077226723 : Int) * 20250118981103371627584815104 + (-6923449405264079631142265625 : Int) * 5184030459162463136661712666624000) * (5184030459162463136661712666624000 : Int) = (79102153026609492417404077226723 : Int) * 5184030459162463136661712666624000 * 20250118981103371627584815104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.lo)) = N3.frac (79102153026609492417404077226723) (5184030459162463136661712666624000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((614382785 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-274263524159 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) - (1 : Rat)) = N3.frac (-274263524159) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-8438531912206270661149 : Int) * (-274263524159 : Int) * (6480038073953078920827140833280000 : Int) = (2314381500969876980465331664198691 : Int) * 23574241182188703245000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) - (1 : Rat))) = N3.frac (2314381500969876980465331664198691) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-401565568311 : Int) * (40500237962206743255169630208 : Int) = (-13846898810424712404014296875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.hi) = N3.frac (-13846898810424712404014296875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2314381500969876980465331664198691 : Int) * 40500237962206743255169630208 + (-13846898810424712404014296875 : Int) * 6480038073953078920827140833280000) * (6480038073953078920827140833280000 : Int) = (98877691301922995823044164198691 : Int) * 6480038073953078920827140833280000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.hi)) = N3.frac (98877691301922995823044164198691) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5184030459162463136661712666624000 : Nat) := by decide +kernel
  have hInt79 : (16777242672 : Int) * 5184030459162463136661712666624000 ≤ (79102153026609492417404077226723 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (79102153026609492417404077226723 : Int) * 1099511627776 < ((16777242672 : Int)+1) * 5184030459162463136661712666624000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.lo))) = N3.frac (16777242672) 1099511627776 := root129_rdn_cert (16777242672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6480038073953078920827140833280000 : Nat) := by decide +kernel
  have hInt83 : ((16777242676 : Int)-1) * 6480038073953078920827140833280000 < (98877691301922995823044164198691 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (98877691301922995823044164198691 : Int) * 1099511627776 ≤ (16777242676 : Int) * 6480038073953078920827140833280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.hi))) = N3.frac (16777242676) 1099511627776 := root129_rup_cert (16777242676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P04.g.lo = N3.frac (1048577667) (68719476736) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (16777242672 : Int) * 68719476736 = (1048577667 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.lo))) = q11EdgeS005G020082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P04.g.hi = N3.frac (4194310669) (274877906944) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (16777242676 : Int) * 274877906944 = (4194310669 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P04AtanValue.hi))) = q11EdgeS005G020082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P04.l.lo = N3.frac (614382785) (274877906944) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (614382785 : Int) * 274877906944 = (614382785 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.lo) = q11EdgeS005G020082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P04.l.hi = N3.frac (2457531141) (1099511627776) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2457531141 : Int) * 1099511627776 = (2457531141 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P04LogValue.hi) = q11EdgeS005G020082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P04.a.lo = N3.frac (-200782784157) (549755813888) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-200782784157 : Int) * 549755813888 = (-200782784157 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P04AtanValue.lo = q11EdgeS005G020082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P04.a.hi = N3.frac (-401565568311) (1099511627776) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-401565568311 : Int) * 1099511627776 = (-401565568311 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P04AtanValue.hi = q11EdgeS005G020082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P04_exact : edge (q11EdgeS005G020082X - pinnedEdge 4) q11EdgeS005G020082Y = q11EdgeS005G020082P04 := by
  rw [q11EdgeS005G020082P04U_exact]
  exact q11EdgeS005G020082P04AtU_exact

end Li2Lean.P0.Q11Data
end
