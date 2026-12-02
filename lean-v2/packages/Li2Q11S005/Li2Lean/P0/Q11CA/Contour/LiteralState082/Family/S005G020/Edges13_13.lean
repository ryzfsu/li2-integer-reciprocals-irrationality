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

def q11EdgeS005G020082F04U : Rat := ((115326234294284421375101 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082F04LogArgument : Rat := ((13787166207417763064157842563346002343742760201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082F04AtanArgument : Rat := ((115326234294284421375101 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082F04U_exact : q11EdgeS005G020082X + frequencyEdge 4 = q11EdgeS005G020082F04U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 2 + (9 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (115326234294284421375101 : Int) * 23574241182188703245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X + frequencyEdge 4) = N3.frac (115326234294284421375101) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082F04U = N3.frac (115326234294284421375101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (115326234294284421375101 : Int) * 23574241182188703245000 = (115326234294284421375101 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X + frequencyEdge 4) = q11EdgeS005G020082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082F04LogArgument_exact : q11EdgeS005G020082F04U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082F04LogArgument := by
  have hBridge1 : q11EdgeS005G020082F04U = N3.frac (115326234294284421375101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (115326234294284421375101 : Int) * (115326234294284421375101 : Int) * (555744847316001828742947680094673530025000000 : Int) = (13300140316500184170722320063346002343742760201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04U * q11EdgeS005G020082F04U) = N3.frac (13300140316500184170722320063346002343742760201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04U ^ 2) = (q11EdgeS005G020082F04U * q11EdgeS005G020082F04U) := pow_two q11EdgeS005G020082F04U
  have hBridge8 : (q11EdgeS005G020082F04U ^ 2) = N3.frac (13300140316500184170722320063346002343742760201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13300140316500184170722320063346002343742760201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (13787166207417763064157842563346002343742760201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082F04U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (13787166207417763064157842563346002343742760201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082F04LogArgument = N3.frac (13787166207417763064157842563346002343742760201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13787166207417763064157842563346002343742760201 : Int) * 555744847316001828742947680094673530025000000 = (13787166207417763064157842563346002343742760201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082F04U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082F04AtanArgument_exact : q11EdgeS005G020082F04U / q11EdgeS005G020082Y = q11EdgeS005G020082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G020082F04U = N3.frac (115326234294284421375101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (115326234294284421375101 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (115326234294284421375101 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04U / q11EdgeS005G020082Y) = N3.frac (115326234294284421375101) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082F04AtanArgument = N3.frac (115326234294284421375101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115326234294284421375101 : Int) * 22068663097650000000000 = (115326234294284421375101 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F04U / q11EdgeS005G020082Y) = q11EdgeS005G020082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082F04LogK : Int := 5
def q11EdgeS005G020082F04LogDown : Rat := ((213102931143 : Rat) / 274877906944)
def q11EdgeS005G020082F04LogUp : Rat := ((852411724573 : Rat) / 1099511627776)
def q11EdgeS005G020082F04LogY : Rat := ((-61774975801 : Rat) / 487980838087)
theorem q11EdgeS005G020082F04LogK_exact : logRed q11EdgeS005G020082F04LogArgument = q11EdgeS005G020082F04LogK := by
  have hBridge1 : q11EdgeS005G020082F04LogArgument = N3.frac (13787166207417763064157842563346002343742760201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9638938078681549695469541771377522046720199 : Int) * 13787166207417763064157842563346002343742760201 + (239127077822866376462800700345734336405200136 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082F04LogArgument.num = (13787166207417763064157842563346002343742760201 : Int) ∧ q11EdgeS005G020082F04LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-9638938078681549695469541771377522046720199) (239127077822866376462800700345734336405200136) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 13787166207417763064157842563346002343742760201 := by decide +kernel
  have hInt6 : (13787166207417763064157842563346002343742760201 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13787166207417763064157842563346002343742760201 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17783835114112058519774325763029552960800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13787166207417763064157842563346002343742760201 : Int) * 1 * (17783835114112058519774325763029552960800000000 : Int) = (13787166207417763064157842563346002343742760201 : Int) * 555744847316001828742947680094673530025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F04LogArgument / pow2z (5 : Int)) = N3.frac (13787166207417763064157842563346002343742760201) (17783835114112058519774325763029552960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17783835114112058519774325763029552960800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13787166207417763064157842563346002343742760201 : Int) * 3 ≤ (4 : Int) * 17783835114112058519774325763029552960800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (17783835114112058519774325763029552960800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 17783835114112058519774325763029552960800000000 ≤ (13787166207417763064157842563346002343742760201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 148 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13787166207417763064157842563346002343742760201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G020082F04LogDown_exact : rdn (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK) = q11EdgeS005G020082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogArgument = N3.frac (13787166207417763064157842563346002343742760201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17783835114112058519774325763029552960800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13787166207417763064157842563346002343742760201 : Int) * 1 * (17783835114112058519774325763029552960800000000 : Int) = (13787166207417763064157842563346002343742760201 : Int) * 555744847316001828742947680094673530025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK) = N3.frac (13787166207417763064157842563346002343742760201) (17783835114112058519774325763029552960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17783835114112058519774325763029552960800000000 : Nat) := by decide +kernel
  have hInt17 : (852411724572 : Int) * 17783835114112058519774325763029552960800000000 ≤ (13787166207417763064157842563346002343742760201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13787166207417763064157842563346002343742760201 : Int) * 1099511627776 < ((852411724572 : Int)+1) * 17783835114112058519774325763029552960800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK)) = N3.frac (852411724572) 1099511627776 := root129_rdn_cert (852411724572 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F04LogDown = N3.frac (213102931143) (274877906944) := by simp only [q11EdgeS005G020082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (852411724572 : Int) * 274877906944 = (213102931143 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK)) = q11EdgeS005G020082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F04LogUp_exact : rup (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK) = q11EdgeS005G020082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogArgument = N3.frac (13787166207417763064157842563346002343742760201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17783835114112058519774325763029552960800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13787166207417763064157842563346002343742760201 : Int) * 1 * (17783835114112058519774325763029552960800000000 : Int) = (13787166207417763064157842563346002343742760201 : Int) * 555744847316001828742947680094673530025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK) = N3.frac (13787166207417763064157842563346002343742760201) (17783835114112058519774325763029552960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17783835114112058519774325763029552960800000000 : Nat) := by decide +kernel
  have hInt17 : ((852411724573 : Int)-1) * 17783835114112058519774325763029552960800000000 < (13787166207417763064157842563346002343742760201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13787166207417763064157842563346002343742760201 : Int) * 1099511627776 ≤ (852411724573 : Int) * 17783835114112058519774325763029552960800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK)) = N3.frac (852411724573) 1099511627776 := root129_rup_cert (852411724573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F04LogUp = N3.frac (852411724573) (1099511627776) := by simp only [q11EdgeS005G020082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (852411724573 : Int) * 1099511627776 = (852411724573 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082F04LogArgument / pow2z q11EdgeS005G020082F04LogK)) = q11EdgeS005G020082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F04LogY_exact : logCoordinate q11EdgeS005G020082F04LogDown = q11EdgeS005G020082F04LogY := by
  have hBridge1 : q11EdgeS005G020082F04LogDown = N3.frac (213102931143) (274877906944) := by simp only [q11EdgeS005G020082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((213102931143 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-61774975801 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082F04LogDown - (1 : Rat)) = N3.frac (-61774975801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((213102931143 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (487980838087 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F04LogDown + (1 : Rat)) = N3.frac (487980838087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-61774975801 : Int) * 274877906944 * (487980838087 : Int) = (-61774975801 : Int) * 274877906944 * (487980838087 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082F04LogDown - (1 : Rat)) / (q11EdgeS005G020082F04LogDown + (1 : Rat))) = N3.frac (-61774975801) (487980838087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082F04LogDown = ((q11EdgeS005G020082F04LogDown - (1 : Rat)) / (q11EdgeS005G020082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082F04LogDown = N3.frac (-61774975801) (487980838087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-61774975801 : Int) * 487980838087 = (-61774975801 : Int) * 487980838087 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082F04LogDown = q11EdgeS005G020082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082F04LogH0 : Rat := ((34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276 : Rat) / 34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205)
def q11EdgeS005G020082F04LogH1 : Rat := ((48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471 : Rat) / 144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445)
def q11EdgeS005G020082F04LogH2 : Rat := ((122931820650196592165303174474265727073730747947876627464605317928633056 : Rat) / 607615893407822790283193435950716736859848195087773541072293177254865405)
def q11EdgeS005G020082F04LogH3 : Rat := ((516777374619099956097534372943156045444226429965 : Rat) / 3572330435702110064519070386266651486292526782943)
def q11EdgeS005G020082F04LogH4 : Rat := ((241247600950720657121788 : Rat) / 2143127685060818188376121)
def q11EdgeS005G020082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F04LogP1 : Rat := ((3816147635214135591601 : Rat) / 238125298340090909819569)
def q11EdgeS005G020082F04LogP2 : Rat := ((14562982773750439287960818078860310261743201 : Rat) / 56703657709557302611413815655026214068135345761)
def q11EdgeS005G020082F04LogP3 : Rat := ((55574492273711931900694982134769139476942236283216426503674454801 : Rat) / 13502575409062728672959854132238149707996626557506078690495403938997009)
def q11EdgeS005G020082F04LogP4 : Rat := ((212080467268552038375074719087774447268399167617260265660159066375236011014123269726401 : Rat) / 3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121)
def q11EdgeS005G020082F04LogP5 : Rat := ((809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001 : Rat) / 765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849)
def q11EdgeS005G020082F04LogP6 : Rat := ((3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601 : Rat) / 182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081)
theorem q11EdgeS005G020082F04LogH6_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 6 0 = q11EdgeS005G020082F04LogH6 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082F04LogH5_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 5 1 = q11EdgeS005G020082F04LogH5 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3816147635214135591601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238125298340090909819569 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH6)) = q11EdgeS005G020082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 5 0 q11EdgeS005G020082F04LogH6 q11EdgeS005G020082F04LogH5 q11EdgeS005G020082F04LogH6_exact hBridge32
theorem q11EdgeS005G020082F04LogH4_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 4 2 = q11EdgeS005G020082F04LogH4 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH4 = N3.frac (241247600950720657121788) (2143127685060818188376121) := by simp only [q11EdgeS005G020082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3816147635214135591601 : Int) * (1 : Int) * (238125298340090909819569 : Int) = (346922512292194144691 : Int) * 238125298340090909819569 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH5) = N3.frac (346922512292194144691) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2143127685060818188376121 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 238125298340090909819569 + (346922512292194144691 : Int) * 9) * (2143127685060818188376121 : Int) = (241247600950720657121788 : Int) * 9 * 238125298340090909819569 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH5)) = N3.frac (241247600950720657121788) (2143127685060818188376121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2143127685060818188376121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2143127685060818188376121 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (241247600950720657121788 : Int) * 2143127685060818188376121 = (241247600950720657121788 : Int) * 2143127685060818188376121 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH5)) = q11EdgeS005G020082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 4 1 q11EdgeS005G020082F04LogH5 q11EdgeS005G020082F04LogH4 q11EdgeS005G020082F04LogH5_exact hBridge32
theorem q11EdgeS005G020082F04LogH3_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 3 3 = q11EdgeS005G020082F04LogH3 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH3 = N3.frac (516777374619099956097534372943156045444226429965) (3572330435702110064519070386266651486292526782943) := by simp only [q11EdgeS005G020082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F04LogH4 = N3.frac (241247600950720657121788) (2143127685060818188376121) := by simp only [q11EdgeS005G020082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2143127685060818188376121 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (510332919386015723502724340895235926613218111849 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3816147635214135591601 : Int) * (241247600950720657121788 : Int) * (510332919386015723502724340895235926613218111849 : Int) = (920636461869176084972861721131445547286902588 : Int) * 238125298340090909819569 * 2143127685060818188376121 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH4) = N3.frac (920636461869176084972861721131445547286902588) (510332919386015723502724340895235926613218111849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (510332919386015723502724340895235926613218111849 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3572330435702110064519070386266651486292526782943 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 510332919386015723502724340895235926613218111849 + (920636461869176084972861721131445547286902588 : Int) * 7) * (3572330435702110064519070386266651486292526782943 : Int) = (516777374619099956097534372943156045444226429965 : Int) * 7 * 510332919386015723502724340895235926613218111849 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH4)) = N3.frac (516777374619099956097534372943156045444226429965) (3572330435702110064519070386266651486292526782943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3572330435702110064519070386266651486292526782943 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3572330435702110064519070386266651486292526782943 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (516777374619099956097534372943156045444226429965 : Int) * 3572330435702110064519070386266651486292526782943 = (516777374619099956097534372943156045444226429965 : Int) * 3572330435702110064519070386266651486292526782943 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH4)) = q11EdgeS005G020082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 3 2 q11EdgeS005G020082F04LogH4 q11EdgeS005G020082F04LogH3 q11EdgeS005G020082F04LogH4_exact hBridge32
theorem q11EdgeS005G020082F04LogH2_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 2 4 = q11EdgeS005G020082F04LogH2 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH2 = N3.frac (122931820650196592165303174474265727073730747947876627464605317928633056) (607615893407822790283193435950716736859848195087773541072293177254865405) := by simp only [q11EdgeS005G020082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F04LogH3 = N3.frac (516777374619099956097534372943156045444226429965) (3572330435702110064519070386266651486292526782943) := by simp only [q11EdgeS005G020082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3572330435702110064519070386266651486292526782943 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121523178681564558056638687190143347371969639017554708214458635450973081 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3816147635214135591601 : Int) * (516777374619099956097534372943156045444226429965 : Int) * (121523178681564558056638687190143347371969639017554708214458635450973081 : Int) = (281728393726406821732897456824475940352221786064383850029336495531995 : Int) * 238125298340090909819569 * 3572330435702110064519070386266651486292526782943 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH3) = N3.frac (281728393726406821732897456824475940352221786064383850029336495531995) (121523178681564558056638687190143347371969639017554708214458635450973081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121523178681564558056638687190143347371969639017554708214458635450973081 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (607615893407822790283193435950716736859848195087773541072293177254865405 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 121523178681564558056638687190143347371969639017554708214458635450973081 + (281728393726406821732897456824475940352221786064383850029336495531995 : Int) * 5) * (607615893407822790283193435950716736859848195087773541072293177254865405 : Int) = (122931820650196592165303174474265727073730747947876627464605317928633056 : Int) * 5 * 121523178681564558056638687190143347371969639017554708214458635450973081 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH3)) = N3.frac (122931820650196592165303174474265727073730747947876627464605317928633056) (607615893407822790283193435950716736859848195087773541072293177254865405) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607615893407822790283193435950716736859848195087773541072293177254865405 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (607615893407822790283193435950716736859848195087773541072293177254865405 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122931820650196592165303174474265727073730747947876627464605317928633056 : Int) * 607615893407822790283193435950716736859848195087773541072293177254865405 = (122931820650196592165303174474265727073730747947876627464605317928633056 : Int) * 607615893407822790283193435950716736859848195087773541072293177254865405 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH3)) = q11EdgeS005G020082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 2 3 q11EdgeS005G020082F04LogH3 q11EdgeS005G020082F04LogH2 q11EdgeS005G020082F04LogH3_exact hBridge32
theorem q11EdgeS005G020082F04LogH1_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 1 5 = q11EdgeS005G020082F04LogH1 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH1 = N3.frac (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471) (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445) := by simp only [q11EdgeS005G020082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F04LogH2 = N3.frac (122931820650196592165303174474265727073730747947876627464605317928633056) (607615893407822790283193435950716736859848195087773541072293177254865405) := by simp only [q11EdgeS005G020082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (607615893407822790283193435950716736859848195087773541072293177254865405 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3816147635214135591601 : Int) * (122931820650196592165303174474265727073730747947876627464605317928633056 : Int) * (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) = (469125976666815965618199114068232839585543278025082231428832408555670079879841091343804562656 : Int) * 238125298340090909819569 * 607615893407822790283193435950716736859848195087773541072293177254865405 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH2) = N3.frac (469125976666815965618199114068232839585543278025082231428832408555670079879841091343804562656) (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 + (469125976666815965618199114068232839585543278025082231428832408555670079879841091343804562656 : Int) * 3) * (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) = (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471 : Int) * 3 * 144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH2)) = N3.frac (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471) (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471 : Int) * 144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 = (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471 : Int) * 144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH2)) = q11EdgeS005G020082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 1 4 q11EdgeS005G020082F04LogH2 q11EdgeS005G020082F04LogH1 q11EdgeS005G020082F04LogH2_exact hBridge32
theorem q11EdgeS005G020082F04LogH0_exact : hsum (q11EdgeS005G020082F04LogY ^ 2) 0 6 = q11EdgeS005G020082F04LogH0 := by
  have hBridge1 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge8 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F04LogH0 = N3.frac (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276) (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205) := by simp only [q11EdgeS005G020082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F04LogH1 = N3.frac (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471) (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445) := by simp only [q11EdgeS005G020082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3816147635214135591601 : Int) * (48698697941306375791376083090765524754004886957662000299846904457388383801779586840909114599471 : Int) * (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) = (185841420986723819280541134437267889736052914365098234036354136781138395397344864575031756273498656824515828746643071 : Int) * 238125298340090909819569 * 144688715893918679477273651930091875743258031038910754205254216146498141165699237248695930110445 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH1) = N3.frac (185841420986723819280541134437267889736052914365098234036354136781138395397344864575031756273498656824515828746643071) (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 + (185841420986723819280541134437267889736052914365098234036354136781138395397344864575031756273498656824515828746643071 : Int) * 1) * (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) = (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276 : Int) * 1 * 34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH1)) = N3.frac (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276) (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276 : Int) * 34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 = (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276 : Int) * 34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F04LogY ^ 2) * q11EdgeS005G020082F04LogH1)) = q11EdgeS005G020082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 0 5 q11EdgeS005G020082F04LogH1 q11EdgeS005G020082F04LogH0 q11EdgeS005G020082F04LogH1_exact hBridge32
theorem q11EdgeS005G020082F04LogP0_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F04LogP0 := by
  have hBridge1 : q11EdgeS005G020082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082F04LogP1_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F04LogP1 := by
  have hBridge1 : q11EdgeS005G020082F04LogP1 = N3.frac (3816147635214135591601) (238125298340090909819569) := by simp only [q11EdgeS005G020082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge10 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3816147635214135591601 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 1 * 238125298340090909819569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogP0 * (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3816147635214135591601 : Int) * 238125298340090909819569 = (3816147635214135591601 : Int) * 238125298340090909819569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F04LogP0 * (q11EdgeS005G020082F04LogY ^ 2)) = q11EdgeS005G020082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 0 q11EdgeS005G020082F04LogP0 q11EdgeS005G020082F04LogP1 q11EdgeS005G020082F04LogP0_exact hBridge19
theorem q11EdgeS005G020082F04LogP2_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F04LogP2 := by
  have hBridge1 : q11EdgeS005G020082F04LogP2 = N3.frac (14562982773750439287960818078860310261743201) (56703657709557302611413815655026214068135345761) := by simp only [q11EdgeS005G020082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F04LogP1 = N3.frac (3816147635214135591601) (238125298340090909819569) := by simp only [q11EdgeS005G020082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge10 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge9.trans hBridge8
  have hInt11 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56703657709557302611413815655026214068135345761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3816147635214135591601 : Int) * (3816147635214135591601 : Int) * (56703657709557302611413815655026214068135345761 : Int) = (14562982773750439287960818078860310261743201 : Int) * 238125298340090909819569 * 238125298340090909819569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogP1 * (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (14562982773750439287960818078860310261743201) (56703657709557302611413815655026214068135345761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56703657709557302611413815655026214068135345761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56703657709557302611413815655026214068135345761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14562982773750439287960818078860310261743201 : Int) * 56703657709557302611413815655026214068135345761 = (14562982773750439287960818078860310261743201 : Int) * 56703657709557302611413815655026214068135345761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F04LogP1 * (q11EdgeS005G020082F04LogY ^ 2)) = q11EdgeS005G020082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 1 q11EdgeS005G020082F04LogP1 q11EdgeS005G020082F04LogP2 q11EdgeS005G020082F04LogP1_exact hBridge19
theorem q11EdgeS005G020082F04LogP3_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F04LogP3 := by
  have hBridge1 : q11EdgeS005G020082F04LogP3 = N3.frac (55574492273711931900694982134769139476942236283216426503674454801) (13502575409062728672959854132238149707996626557506078690495403938997009) := by simp only [q11EdgeS005G020082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F04LogP2 = N3.frac (14562982773750439287960818078860310261743201) (56703657709557302611413815655026214068135345761) := by simp only [q11EdgeS005G020082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge10 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge9.trans hBridge8
  have hInt11 : (56703657709557302611413815655026214068135345761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13502575409062728672959854132238149707996626557506078690495403938997009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14562982773750439287960818078860310261743201 : Int) * (3816147635214135591601 : Int) * (13502575409062728672959854132238149707996626557506078690495403938997009 : Int) = (55574492273711931900694982134769139476942236283216426503674454801 : Int) * 56703657709557302611413815655026214068135345761 * 238125298340090909819569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogP2 * (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (55574492273711931900694982134769139476942236283216426503674454801) (13502575409062728672959854132238149707996626557506078690495403938997009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13502575409062728672959854132238149707996626557506078690495403938997009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13502575409062728672959854132238149707996626557506078690495403938997009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55574492273711931900694982134769139476942236283216426503674454801 : Int) * 13502575409062728672959854132238149707996626557506078690495403938997009 = (55574492273711931900694982134769139476942236283216426503674454801 : Int) * 13502575409062728672959854132238149707996626557506078690495403938997009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F04LogP2 * (q11EdgeS005G020082F04LogY ^ 2)) = q11EdgeS005G020082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 2 q11EdgeS005G020082F04LogP2 q11EdgeS005G020082F04LogP3 q11EdgeS005G020082F04LogP2_exact hBridge19
theorem q11EdgeS005G020082F04LogP4_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F04LogP4 := by
  have hBridge1 : q11EdgeS005G020082F04LogP4 = N3.frac (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401) (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121) := by simp only [q11EdgeS005G020082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F04LogP3 = N3.frac (55574492273711931900694982134769139476942236283216426503674454801) (13502575409062728672959854132238149707996626557506078690495403938997009) := by simp only [q11EdgeS005G020082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge10 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge9.trans hBridge8
  have hInt11 : (13502575409062728672959854132238149707996626557506078690495403938997009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55574492273711931900694982134769139476942236283216426503674454801 : Int) * (3816147635214135591601 : Int) * (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 : Int) = (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401 : Int) * 13502575409062728672959854132238149707996626557506078690495403938997009 * 238125298340090909819569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogP3 * (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401) (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401 : Int) * 3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 = (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401 : Int) * 3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F04LogP3 * (q11EdgeS005G020082F04LogY ^ 2)) = q11EdgeS005G020082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 3 q11EdgeS005G020082F04LogP3 q11EdgeS005G020082F04LogP4 q11EdgeS005G020082F04LogP3_exact hBridge19
theorem q11EdgeS005G020082F04LogP5_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F04LogP5 := by
  have hBridge1 : q11EdgeS005G020082F04LogP5 = N3.frac (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001) (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849) := by simp only [q11EdgeS005G020082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F04LogP4 = N3.frac (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401) (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121) := by simp only [q11EdgeS005G020082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge10 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge9.trans hBridge8
  have hInt11 : (3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (212080467268552038375074719087774447268399167617260265660159066375236011014123269726401 : Int) * (3816147635214135591601 : Int) * (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 : Int) = (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001 : Int) * 3215304797642637321717192265113152794294622911975794537894538136588847581459983049971020669121 * 238125298340090909819569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogP4 * (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001) (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001 : Int) * 765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 = (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001 : Int) * 765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F04LogP4 * (q11EdgeS005G020082F04LogY ^ 2)) = q11EdgeS005G020082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 4 q11EdgeS005G020082F04LogP4 q11EdgeS005G020082F04LogP5 q11EdgeS005G020082F04LogP4_exact hBridge19
theorem q11EdgeS005G020082F04LogP6_exact : (q11EdgeS005G020082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F04LogP6 := by
  have hBridge1 : q11EdgeS005G020082F04LogP6 = N3.frac (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601) (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081) := by simp only [q11EdgeS005G020082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F04LogP5 = N3.frac (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001) (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849) := by simp only [q11EdgeS005G020082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge10 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge9.trans hBridge8
  have hInt11 : (765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (809330373641993747445038539475200894061173162050845782168425723397593512492405457239380911540838371543558001 : Int) * (3816147635214135591601 : Int) * (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 : Int) = (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601 : Int) * 765645414192978643717338001452668498353478449905933685536233942082462408447093798156460594277411214358848559759828849 * 238125298340090909819569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F04LogP5 * (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601) (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601 : Int) * 182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 = (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601 : Int) * 182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F04LogP5 * (q11EdgeS005G020082F04LogY ^ 2)) = q11EdgeS005G020082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04LogY ^ 2) 5 q11EdgeS005G020082F04LogP5 q11EdgeS005G020082F04LogP6 q11EdgeS005G020082F04LogP5_exact hBridge19
def q11EdgeS005G020082F04LogPositive : QI := ⟨((55167724005 : Rat) / 17179869184), ((882683584083 : Rat) / 274877906944)⟩
theorem q11EdgeS005G020082F04LogPositive_exact : logPos q11EdgeS005G020082F04LogArgument q11EdgeS005G020082F04LogK = q11EdgeS005G020082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082F04LogArgument q11EdgeS005G020082F04LogK q11EdgeS005G020082F04LogDown q11EdgeS005G020082F04LogUp q11EdgeS005G020082F04LogY q11EdgeS005G020082F04LogH0 q11EdgeS005G020082F04LogP6 q11EdgeS005G020082F04LogPositive
    q11EdgeS005G020082F04LogDown_exact q11EdgeS005G020082F04LogUp_exact q11EdgeS005G020082F04LogY_exact q11EdgeS005G020082F04LogH0_exact q11EdgeS005G020082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F04LogDown = N3.frac (213102931143) (274877906944) := by simp only [q11EdgeS005G020082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F04LogUp = N3.frac (852411724573) (1099511627776) := by simp only [q11EdgeS005G020082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F04LogY = N3.frac (-61774975801) (487980838087) := by simp only [q11EdgeS005G020082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082F04LogH0 = N3.frac (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276) (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205) := by simp only [q11EdgeS005G020082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F04LogP6 = N3.frac (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601) (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081) := by simp only [q11EdgeS005G020082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (213102931143 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (487980838087 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-61774975801 : Int) * 1 < (0 : Int) * 487980838087 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082F04LogY) = N3.frac (61774975801) (487980838087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-61774975801) (487980838087))
  have hInt18 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-61774975801 : Int) * (34639885059670762786560751199807350315642583160132114083166881530491946775516565781615758498757003302972701017938941276 : Int) * (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) = (-2139878061310582812167001733384480781610750286482291455450605407990773855682915830433938131940973967620415676746786164220460062076 : Int) * 487980838087 * 34454043638684038967280210065370082425906530245767015849130527393710808380119220917040726742483504646148185189192298205 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0) = N3.frac (-2139878061310582812167001733384480781610750286482291455450605407990773855682915830433938131940973967620415676746786164220460062076) (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2139878061310582812167001733384480781610750286482291455450605407990773855682915830433938131940973967620415676746786164220460062076 : Int) * (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) = (-4279756122621165624334003466768961563221500572964582910901210815981547711365831660867876263881947935240831353493572328440920124152 : Int) * 1 * 16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) = N3.frac (-4279756122621165624334003466768961563221500572964582910901210815981547711365831660867876263881947935240831353493572328440920124152) (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88968443235368666488016242377894030866619924537045993989880824125287842971720504130717012716441291326073351746361942879969248725587200651873390448187047 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61774975801 : Int) * (3088524191480867214357657822988428342904198643203920323911624700023942066291806115642437921046230297250984238163478871084591949601 : Int) * (88968443235368666488016242377894030866619924537045993989880824125287842971720504130717012716441291326073351746361942879969248725587200651873390448187047 : Int) = (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * 487980838087 * 182319542677425514554897794186783053092690903813690088704035928574795220105985637045642071489435064879519923079118343520050172214636910946081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) = N3.frac (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401) (88968443235368666488016242377894030866619924537045993989880824125287842971720504130717012716441291326073351746361942879969248725587200651873390448187047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (487980838087 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-61774975801 : Int) * (-61774975801 : Int) * (238125298340090909819569 : Int) = (3816147635214135591601 : Int) * 487980838087 * 487980838087 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) = N3.frac (3816147635214135591601) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082F04LogY ^ 2) = (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogY) := pow_two q11EdgeS005G020082F04LogY
  have hBridge39 : (q11EdgeS005G020082F04LogY ^ 2) = N3.frac (3816147635214135591601) (238125298340090909819569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 238125298340090909819569 - (3816147635214135591601 : Int) * 1) * (238125298340090909819569 : Int) = (234309150704876774227968 : Int) * 1 * 238125298340090909819569 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2)) = N3.frac (234309150704876774227968) (238125298340090909819569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (88968443235368666488016242377894030866619924537045993989880824125287842971720504130717012716441291326073351746361942879969248725587200651873390448187047 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (238125298340090909819569 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (87542653045800328761819419475515412919410512197915473871991138490220262817010402132960414846350208031435022975346810113734986245930149829740877928464384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (234309150704876774227968 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * 238125298340090909819569 * (87542653045800328761819419475515412919410512197915473871991138490220262817010402132960414846350208031435022975346810113734986245930149829740877928464384 : Int) = (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * 88968443235368666488016242377894030866619924537045993989880824125287842971720504130717012716441291326073351746361942879969248725587200651873390448187047 * (234309150704876774227968 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))) = N3.frac (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401) (87542653045800328761819419475515412919410512197915473871991138490220262817010402132960414846350208031435022975346810113734986245930149829740877928464384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (87542653045800328761819419475515412919410512197915473871991138490220262817010402132960414846350208031435022975346810113734986245930149829740877928464384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * (43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 : Int) = (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * 1 * 87542653045800328761819419475515412919410512197915473871991138490220262817010402132960414846350208031435022975346810113734986245930149829740877928464384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2)))) = N3.frac (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401) (43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G020082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G020082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G020082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((852411724573 : Int) * 274877906944 - (213102931143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082F04LogUp - q11EdgeS005G020082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (852411724572 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (213102931143 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (852411724572 : Int) = (1 : Int) * 1099511627776 * (213102931143 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F04LogUp - q11EdgeS005G020082F04LogDown) / q11EdgeS005G020082F04LogDown) = N3.frac (1) (852411724572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4279756122621165624334003466768961563221500572964582910901210815981547711365831660867876263881947935240831353493572328440920124152 : Int) * 43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 - (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * 16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835) * (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) = (-167131003722088865881596798530761375121645059752755508170794005062204225400912189764545762792244513524042873258822036683722645603861134340318571884194871 : Int) * 16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 * 43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) = N3.frac (-167131003722088865881596798530761375121645059752755508170794005062204225400912189764545762792244513524042873258822036683722645603861134340318571884194871) (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-167131003722088865881596798530761375121645059752755508170794005062204225400912189764545762792244513524042873258822036683722645603861134340318571884194871 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880) * (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 : Int) = (40213906553872802434731376322847068435533921200022032913744972649210293649363833308429879618525058670602065556763982088489070882526579917003730359061402345150233858021 : Int) * 656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogK : Rat) * L2.lo)) = N3.frac (40213906553872802434731376322847068435533921200022032913744972649210293649363833308429879618525058670602065556763982088489070882526579917003730359061402345150233858021) (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4279756122621165624334003466768961563221500572964582910901210815981547711365831660867876263881947935240831353493572328440920124152 : Int) * 43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 + (190793507189533662521438591774148502385929401245219211117972697506572905265802260598395410141275625214952588135981327943225466310561186605401 : Int) * 16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835) * (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) = (-167131003716365060665910788655118217368420604681177626133437428728665044475715002606571694974292651219804604502373459039643205765564370351001736286032841 : Int) * 16812913090291108349043562878668705878010138710055602478199726707839312086240840292075034535708654025000349785016138332681525733835 * 43771326522900164380909709737757706459705256098957736935995569245110131408505201066480207423175104015717511487673405056867493122965074914870438964232192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) = N3.frac (-167131003716365060665910788655118217368420604681177626133437428728665044475715002606571694974292651219804604502373459039643205765564370351001736286032841) (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (852411724572 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-167131003716365060665910788655118217368420604681177626133437428728665044475715002606571694974292651219804604502373459039643205765564370351001736286032841 : Int) * 852411724572 + (1 : Int) * 656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880) * (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) = (-167131003715594810939262355530011714377026453131687530012732229379486971097941054956080580940863090032509252894676869506681019685872859726892896545657801 : Int) * 656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 * 852411724572 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogUp - q11EdgeS005G020082F04LogDown) / q11EdgeS005G020082F04LogDown)) = N3.frac (-167131003715594810939262355530011714377026453131687530012732229379486971097941054956080580940863090032509252894676869506681019685872859726892896545657801) (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-167131003715594810939262355530011714377026453131687530012732229379486971097941054956080580940863090032509252894676869506681019685872859726892896545657801 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880) * (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 : Int) = (40213906553996666702950700291543036549875405934583949382222978437825312199724909711129320416464727584853767596880927354797291541392771399408262549818380391922528530459 : Int) * 656569897843502465713645646066365596895578841484366054039933538676651971127578015997203111347626560235762672315101075853012396844476123723056584463482880 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogUp - q11EdgeS005G020082F04LogDown) / q11EdgeS005G020082F04LogDown)) + ((q11EdgeS005G020082F04LogK : Rat) * L2.hi)) = N3.frac (40213906553996666702950700291543036549875405934583949382222978437825312199724909711129320416464727584853767596880927354797291541392771399408262549818380391922528530459) (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3530734336320 : Int) * 12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 ≤ (40213906553872802434731376322847068435533921200022032913744972649210293649363833308429879618525058670602065556763982088489070882526579917003730359061402345150233858021 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (40213906553872802434731376322847068435533921200022032913744972649210293649363833308429879618525058670602065556763982088489070882526579917003730359061402345150233858021 : Int) * 1099511627776 < ((3530734336320 : Int)+1) * 12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogK : Rat) * L2.lo))) = N3.frac (3530734336320) 1099511627776 := root129_rdn_cert (3530734336320 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3530734336332 : Int)-1) * 12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 < (40213906553996666702950700291543036549875405934583949382222978437825312199724909711129320416464727584853767596880927354797291541392771399408262549818380391922528530459 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (40213906553996666702950700291543036549875405934583949382222978437825312199724909711129320416464727584853767596880927354797291541392771399408262549818380391922528530459 : Int) * 1099511627776 ≤ (3530734336332 : Int) * 12523076969976472200653946801497756898795677976310082512663527272732772276450691528266966082527667240824941107084294812259910523309252237759715737600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogUp - q11EdgeS005G020082F04LogDown) / q11EdgeS005G020082F04LogDown)) + ((q11EdgeS005G020082F04LogK : Rat) * L2.hi))) = N3.frac (3530734336332) 1099511627776 := root129_rup_cert (3530734336332 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082F04LogPositive.lo = N3.frac (55167724005) (17179869184) := by simp only [q11EdgeS005G020082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082F04LogPositive.hi = N3.frac (882683584083) (274877906944) := by simp only [q11EdgeS005G020082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3530734336320 : Int) * 17179869184 = (55167724005 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogK : Rat) * L2.lo))) = q11EdgeS005G020082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3530734336332 : Int) * 274877906944 = (882683584083 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082F04LogY * q11EdgeS005G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F04LogY) * q11EdgeS005G020082F04LogP6) / ((1 : Rat) - (q11EdgeS005G020082F04LogY ^ 2))))) + ((q11EdgeS005G020082F04LogUp - q11EdgeS005G020082F04LogDown) / q11EdgeS005G020082F04LogDown)) + ((q11EdgeS005G020082F04LogK : Rat) * L2.hi))) = q11EdgeS005G020082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082F04LogValue : QI := ⟨((55167724005 : Rat) / 17179869184), ((882683584083 : Rat) / 274877906944)⟩
theorem q11EdgeS005G020082F04LogValue_exact : logI q11EdgeS005G020082F04LogArgument = q11EdgeS005G020082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082F04LogArgument q11EdgeS005G020082F04LogK q11EdgeS005G020082F04LogPositive q11EdgeS005G020082F04LogValue q11EdgeS005G020082F04LogK_exact q11EdgeS005G020082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F04LogArgument = N3.frac (13787166207417763064157842563346002343742760201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (13787166207417763064157842563346002343742760201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F04LogPositive.lo = N3.frac (55167724005) (17179869184) := by simp only [q11EdgeS005G020082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082F04LogPositive.hi = N3.frac (882683584083) (274877906944) := by simp only [q11EdgeS005G020082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082F04LogValue.lo = N3.frac (55167724005) (17179869184) := by simp only [q11EdgeS005G020082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082F04LogValue.hi = N3.frac (882683584083) (274877906944) := by simp only [q11EdgeS005G020082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (55167724005 : Int) * 17179869184 = (55167724005 : Int) * 17179869184 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F04LogPositive.lo = q11EdgeS005G020082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (882683584083 : Int) * 274877906944 = (882683584083 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082F04LogPositive.hi = q11EdgeS005G020082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082F04AtanMagnitude : Rat := ((115326234294284421375101 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082F04AtanReduced : Rat := ((22068663097650000000000 : Rat) / 115326234294284421375101)
def q11EdgeS005G020082F04AtanRatio : Rat := ((-27051581903684421375101 : Rat) / 483373600274787685500404)
def q11EdgeS005G020082F04AtanDown : Rat := ((-30766604585 : Rat) / 549755813888)
def q11EdgeS005G020082F04AtanUp : Rat := ((-61533209169 : Rat) / 1099511627776)
def q11EdgeS005G020082F04AtanIndex : Nat := 1
theorem q11EdgeS005G020082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082F04AtanArgument = q11EdgeS005G020082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082F04AtanArgument = N3.frac (115326234294284421375101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 22068663097650000000000 ≤ (115326234294284421375101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082F04AtanMagnitude = N3.frac (115326234294284421375101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (115326234294284421375101 : Int) * 22068663097650000000000 = (115326234294284421375101 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F04AtanArgument = q11EdgeS005G020082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082F04AtanMagnitude = q11EdgeS005G020082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G020082F04AtanMagnitude = N3.frac (115326234294284421375101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 22068663097650000000000 < (115326234294284421375101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 22068663097650000000000 * (115326234294284421375101 : Int) = (22068663097650000000000 : Int) * 1 * (115326234294284421375101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G020082F04AtanMagnitude) = N3.frac (22068663097650000000000) (115326234294284421375101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G020082F04AtanReduced = N3.frac (22068663097650000000000) (115326234294284421375101) := by simp only [q11EdgeS005G020082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (22068663097650000000000 : Int) * 115326234294284421375101 = (22068663097650000000000 : Int) * 115326234294284421375101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G020082F04AtanMagnitude) = q11EdgeS005G020082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G020082F04AtanIndex_exact : atIdx q11EdgeS005G020082F04AtanReduced = q11EdgeS005G020082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G020082F04AtanReduced = N3.frac (22068663097650000000000) (115326234294284421375101) := by simp only [q11EdgeS005G020082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (115326234294284421375101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 115326234294284421375101 ≤ (22068663097650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (115326234294284421375101 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (22068663097650000000000 : Int) * 8 < (3 : Int) * 115326234294284421375101 := by decide +kernel
  have hBridge25 : q11EdgeS005G020082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G020082F04AtanIndex]
theorem q11EdgeS005G020082F04AtanRatio_exact : (q11EdgeS005G020082F04AtanReduced - (q11EdgeS005G020082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082F04AtanReduced * ((q11EdgeS005G020082F04AtanIndex : Rat) / 4)) = q11EdgeS005G020082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G020082F04AtanReduced = N3.frac (22068663097650000000000) (115326234294284421375101) := by simp only [q11EdgeS005G020082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G020082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G020082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (461304937177137685500404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((22068663097650000000000 : Int) * 4 - (1 : Int) * 115326234294284421375101) * (461304937177137685500404 : Int) = (-27051581903684421375101 : Int) * 115326234294284421375101 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082F04AtanReduced - ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-27051581903684421375101) (461304937177137685500404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22068663097650000000000 : Int) * (1 : Int) * (115326234294284421375101 : Int) = (5517165774412500000000 : Int) * 115326234294284421375101 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F04AtanReduced * ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5517165774412500000000) (115326234294284421375101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 115326234294284421375101 + (5517165774412500000000 : Int) * 1) * (115326234294284421375101 : Int) = (120843400068696921375101 : Int) * 1 * 115326234294284421375101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082F04AtanReduced * ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (120843400068696921375101) (115326234294284421375101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461304937177137685500404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (115326234294284421375101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (483373600274787685500404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (120843400068696921375101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-27051581903684421375101 : Int) * 115326234294284421375101 * (483373600274787685500404 : Int) = (-27051581903684421375101 : Int) * 461304937177137685500404 * (120843400068696921375101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082F04AtanReduced - ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F04AtanReduced * ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-27051581903684421375101) (483373600274787685500404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082F04AtanRatio = N3.frac (-27051581903684421375101) (483373600274787685500404) := by simp only [q11EdgeS005G020082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (483373600274787685500404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (483373600274787685500404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-27051581903684421375101 : Int) * 483373600274787685500404 = (-27051581903684421375101 : Int) * 483373600274787685500404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082F04AtanReduced - ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F04AtanReduced * ((q11EdgeS005G020082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082F04AtanDown_exact : rdn q11EdgeS005G020082F04AtanRatio = q11EdgeS005G020082F04AtanDown := by
  have hBridge1 : q11EdgeS005G020082F04AtanRatio = N3.frac (-27051581903684421375101) (483373600274787685500404) := by simp only [q11EdgeS005G020082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (483373600274787685500404 : Nat) := by decide +kernel
  have hInt3 : (-61533209170 : Int) * 483373600274787685500404 ≤ (-27051581903684421375101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-27051581903684421375101 : Int) * 1099511627776 < ((-61533209170 : Int)+1) * 483373600274787685500404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082F04AtanRatio) = N3.frac (-61533209170) 1099511627776 := root129_rdn_cert (-61533209170 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-61533209170 : Int) * 549755813888 = (-30766604585 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082F04AtanRatio) = q11EdgeS005G020082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082F04AtanUp_exact : rup q11EdgeS005G020082F04AtanRatio = q11EdgeS005G020082F04AtanUp := by
  have hBridge1 : q11EdgeS005G020082F04AtanRatio = N3.frac (-27051581903684421375101) (483373600274787685500404) := by simp only [q11EdgeS005G020082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (483373600274787685500404 : Nat) := by decide +kernel
  have hInt3 : ((-61533209169 : Int)-1) * 483373600274787685500404 < (-27051581903684421375101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-27051581903684421375101 : Int) * 1099511627776 ≤ (-61533209169 : Int) * 483373600274787685500404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082F04AtanRatio) = N3.frac (-61533209169) 1099511627776 := root129_rup_cert (-61533209169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F04AtanUp = N3.frac (-61533209169) (1099511627776) := by simp only [q11EdgeS005G020082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-61533209169 : Int) * 1099511627776 = (-61533209169 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082F04AtanRatio) = q11EdgeS005G020082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082F04AtanH0 : Rat := ((1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G020082F04AtanH1 : Rat := ((1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G020082F04AtanH2 : Rat := ((19088944876861655865259331525679256832289860581544765476165800330462339637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G020082F04AtanH3 : Rat := ((9021069096922346465830261491587092391270455838239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G020082F04AtanH4 : Rat := ((3316026748321022543241959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G020082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F04AtanP1 : Rat := ((946583957689743022225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G020082F04AtanP2 : Rat := ((896021188955577208057504325358076843950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G020082F04AtanP3 : Rat := ((848159283215439333669942342596974475820343752783418796177640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G020082F04AtanP4 : Rat := ((802853971057366195291944196403939987574355340703467414257241074079890247657437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G020082F04AtanP5 : Rat := ((759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G020082F04AtanP6 : Rat := ((719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G020082F04AtanH6_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 6 0 = q11EdgeS005G020082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082F04AtanH5_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 5 1 = q11EdgeS005G020082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-946583957689743022225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH6)) = q11EdgeS005G020082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F04AtanDown ^ 2) 5 0 q11EdgeS005G020082F04AtanH6 q11EdgeS005G020082F04AtanH5 q11EdgeS005G020082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_416fca45453b3e71 : q11EdgeS005G020082F04AtanH4 = N3.frac (3316026748321022543241959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanH4_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 4 2 = q11EdgeS005G020082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH4 = N3.frac (3316026748321022543241959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_416fca45453b3e71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-946583957689743022225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-946583957689743022225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH5) = N3.frac (-946583957689743022225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-946583957689743022225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316026748321022543241959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH5)) = N3.frac (3316026748321022543241959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316026748321022543241959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316026748321022543241959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH5)) = q11EdgeS005G020082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F04AtanDown ^ 2) 4 1 q11EdgeS005G020082F04AtanH5 q11EdgeS005G020082F04AtanH4 q11EdgeS005G020082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e5f5281aa531bf7 : q11EdgeS005G020082F04AtanH3 = N3.frac (9021069096922346465830261491587092391270455838239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanH3_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 3 3 = q11EdgeS005G020082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH3 = N3.frac (9021069096922346465830261491587092391270455838239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e5f5281aa531bf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F04AtanH4 = N3.frac (3316026748321022543241959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_416fca45453b3e71
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-946583957689743022225 : Int) * (3316026748321022543241959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3138897723230762936434058692129827550089538775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH4) = N3.frac (-3138897723230762936434058692129827550089538775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3138897723230762936434058692129827550089538775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9021069096922346465830261491587092391270455838239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH4)) = N3.frac (9021069096922346465830261491587092391270455838239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9021069096922346465830261491587092391270455838239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9021069096922346465830261491587092391270455838239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH4)) = q11EdgeS005G020082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F04AtanDown ^ 2) 3 2 q11EdgeS005G020082F04AtanH4 q11EdgeS005G020082F04AtanH3 q11EdgeS005G020082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_66bcf86ef704cadf : q11EdgeS005G020082F04AtanH2 = N3.frac (19088944876861655865259331525679256832289860581544765476165800330462339637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanH2_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 2 4 = q11EdgeS005G020082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH2 = N3.frac (19088944876861655865259331525679256832289860581544765476165800330462339637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66bcf86ef704cadf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F04AtanH3 = N3.frac (9021069096922346465830261491587092391270455838239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e5f5281aa531bf7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-946583957689743022225 : Int) * (9021069096922346465830261491587092391270455838239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8539199288357390701962344910531544380922697862309210948943363581861775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH3) = N3.frac (-8539199288357390701962344910531544380922697862309210948943363581861775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8539199288357390701962344910531544380922697862309210948943363581861775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19088944876861655865259331525679256832289860581544765476165800330462339637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH3)) = N3.frac (19088944876861655865259331525679256832289860581544765476165800330462339637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19088944876861655865259331525679256832289860581544765476165800330462339637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19088944876861655865259331525679256832289860581544765476165800330462339637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH3)) = q11EdgeS005G020082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F04AtanDown ^ 2) 2 3 q11EdgeS005G020082F04AtanH3 q11EdgeS005G020082F04AtanH2 q11EdgeS005G020082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56b6502de73e07e9 : q11EdgeS005G020082F04AtanH1 = N3.frac (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanH1_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 1 5 = q11EdgeS005G020082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH1 = N3.frac (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56b6502de73e07e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F04AtanH2 = N3.frac (19088944876861655865259331525679256832289860581544765476165800330462339637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66bcf86ef704cadf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-946583957689743022225 : Int) * (19088944876861655865259331525679256832289860581544765476165800330462339637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-3613857797932210096192485171294837351006690480750510736360919012708077883637680296353757886465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH2) = N3.frac (-3613857797932210096192485171294837351006690480750510736360919012708077883637680296353757886465) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-3613857797932210096192485171294837351006690480750510736360919012708077883637680296353757886465 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH2)) = N3.frac (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH2)) = q11EdgeS005G020082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F04AtanDown ^ 2) 1 4 q11EdgeS005G020082F04AtanH2 q11EdgeS005G020082F04AtanH1 q11EdgeS005G020082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69e53afc463998aa : q11EdgeS005G020082F04AtanH0 = N3.frac (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanH0_exact : hsum (-q11EdgeS005G020082F04AtanDown ^ 2) 0 6 = q11EdgeS005G020082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge8 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (-946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F04AtanH0 = N3.frac (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69e53afc463998aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F04AtanH1 = N3.frac (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56b6502de73e07e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-946583957689743022225 : Int) * (1923780694146326497064940382505136953560027468364510387145539906795623002801237191013428437747711 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1821019943192150782684275757707975681846316716969193379615580072238181498514375010118910911838228187283293457215876975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH1) = N3.frac (-1821019943192150782684275757707975681846316716969193379615580072238181498514375010118910911838228187283293457215876975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1821019943192150782684275757707975681846316716969193379615580072238181498514375010118910911838228187283293457215876975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH1)) = N3.frac (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F04AtanDown ^ 2)) * q11EdgeS005G020082F04AtanH1)) = q11EdgeS005G020082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F04AtanDown ^ 2) 0 5 q11EdgeS005G020082F04AtanH1 q11EdgeS005G020082F04AtanH0 q11EdgeS005G020082F04AtanH1_exact hBridge33
theorem q11EdgeS005G020082F04AtanP0_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9bd6a7c18d955c52 : q11EdgeS005G020082F04AtanP1 = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanP1_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP1 = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9bd6a7c18d955c52
  have hBridge2 : q11EdgeS005G020082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge10 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (946583957689743022225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F04AtanP0 * (q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (946583957689743022225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (946583957689743022225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F04AtanP0 * (q11EdgeS005G020082F04AtanDown ^ 2)) = q11EdgeS005G020082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04AtanDown ^ 2) 0 q11EdgeS005G020082F04AtanP0 q11EdgeS005G020082F04AtanP1 q11EdgeS005G020082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5d5c1eb40c61c37d : q11EdgeS005G020082F04AtanP2 = N3.frac (896021188955577208057504325358076843950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanP2_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP2 = N3.frac (896021188955577208057504325358076843950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5d5c1eb40c61c37d
  have hBridge2 : q11EdgeS005G020082F04AtanP1 = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9bd6a7c18d955c52
  have hBridge3 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge10 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (946583957689743022225 : Int) * (946583957689743022225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (896021188955577208057504325358076843950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F04AtanP1 * (q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (896021188955577208057504325358076843950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (896021188955577208057504325358076843950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (896021188955577208057504325358076843950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F04AtanP1 * (q11EdgeS005G020082F04AtanDown ^ 2)) = q11EdgeS005G020082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04AtanDown ^ 2) 1 q11EdgeS005G020082F04AtanP1 q11EdgeS005G020082F04AtanP2 q11EdgeS005G020082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad956592c6947307 : q11EdgeS005G020082F04AtanP3 = N3.frac (848159283215439333669942342596974475820343752783418796177640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanP3_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP3 = N3.frac (848159283215439333669942342596974475820343752783418796177640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad956592c6947307
  have hBridge2 : q11EdgeS005G020082F04AtanP2 = N3.frac (896021188955577208057504325358076843950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5d5c1eb40c61c37d
  have hBridge3 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge10 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (896021188955577208057504325358076843950625 : Int) * (946583957689743022225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (848159283215439333669942342596974475820343752783418796177640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F04AtanP2 * (q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (848159283215439333669942342596974475820343752783418796177640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (848159283215439333669942342596974475820343752783418796177640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (848159283215439333669942342596974475820343752783418796177640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F04AtanP2 * (q11EdgeS005G020082F04AtanDown ^ 2)) = q11EdgeS005G020082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04AtanDown ^ 2) 2 q11EdgeS005G020082F04AtanP2 q11EdgeS005G020082F04AtanP3 q11EdgeS005G020082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4370cf943d79c340 : q11EdgeS005G020082F04AtanP4 = N3.frac (802853971057366195291944196403939987574355340703467414257241074079890247657437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanP4_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP4 = N3.frac (802853971057366195291944196403939987574355340703467414257241074079890247657437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4370cf943d79c340
  have hBridge2 : q11EdgeS005G020082F04AtanP3 = N3.frac (848159283215439333669942342596974475820343752783418796177640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad956592c6947307
  have hBridge3 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge10 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (848159283215439333669942342596974475820343752783418796177640625 : Int) * (946583957689743022225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (802853971057366195291944196403939987574355340703467414257241074079890247657437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F04AtanP3 * (q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (802853971057366195291944196403939987574355340703467414257241074079890247657437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (802853971057366195291944196403939987574355340703467414257241074079890247657437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (802853971057366195291944196403939987574355340703467414257241074079890247657437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F04AtanP3 * (q11EdgeS005G020082F04AtanDown ^ 2)) = q11EdgeS005G020082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04AtanDown ^ 2) 3 q11EdgeS005G020082F04AtanP3 q11EdgeS005G020082F04AtanP4 q11EdgeS005G020082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48242b7a8c0e5ad4 : q11EdgeS005G020082F04AtanP5 = N3.frac (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanP5_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP5 = N3.frac (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48242b7a8c0e5ad4
  have hBridge2 : q11EdgeS005G020082F04AtanP4 = N3.frac (802853971057366195291944196403939987574355340703467414257241074079890247657437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4370cf943d79c340
  have hBridge3 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge10 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (802853971057366195291944196403939987574355340703467414257241074079890247657437890625 : Int) * (946583957689743022225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F04AtanP4 * (q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F04AtanP4 * (q11EdgeS005G020082F04AtanDown ^ 2)) = q11EdgeS005G020082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04AtanDown ^ 2) 4 q11EdgeS005G020082F04AtanP4 q11EdgeS005G020082F04AtanP5 q11EdgeS005G020082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1020439de9757dcd : q11EdgeS005G020082F04AtanP6 = N3.frac (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanP6_exact : (q11EdgeS005G020082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G020082F04AtanP6 = N3.frac (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1020439de9757dcd
  have hBridge2 : q11EdgeS005G020082F04AtanP5 = N3.frac (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48242b7a8c0e5ad4
  have hBridge3 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30766604585 : Int) * (-30766604585 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (946583957689743022225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F04AtanDown ^ 2) = (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanDown) := pow_two q11EdgeS005G020082F04AtanDown
  have hBridge10 : (q11EdgeS005G020082F04AtanDown ^ 2) = N3.frac (946583957689743022225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (759968689370408091539933746044441840052366654054236148211056643652068156779556149505090640304916494140625 : Int) * (946583957689743022225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F04AtanP5 * (q11EdgeS005G020082F04AtanDown ^ 2)) = N3.frac (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F04AtanP5 * (q11EdgeS005G020082F04AtanDown ^ 2)) = q11EdgeS005G020082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F04AtanDown ^ 2) 5 q11EdgeS005G020082F04AtanP5 q11EdgeS005G020082F04AtanP6 q11EdgeS005G020082F04AtanP5_exact hBridge19
def q11EdgeS005G020082F04AtanSeries : QI := ⟨((-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965 : Rat) / (9009 * 2 ^ 507)), ((-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G020082F04AtanShifted : QI := ⟨((340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G020082F04AtanPositive : QI := ⟨((2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G020082F04AtanValue : QI := ⟨((1519221026799 : Rat) / 1099511627776), ((1519221026801 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1dd2b1bcc9b39dc0 : q11EdgeS005G020082F04AtanSeries.lo = N3.frac (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a27e864efdcacd35 : q11EdgeS005G020082F04AtanSeries.hi = N3.frac (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanSeries_exact : atser q11EdgeS005G020082F04AtanRatio = q11EdgeS005G020082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082F04AtanRatio q11EdgeS005G020082F04AtanDown q11EdgeS005G020082F04AtanUp q11EdgeS005G020082F04AtanH0 q11EdgeS005G020082F04AtanP6 q11EdgeS005G020082F04AtanSeries
    q11EdgeS005G020082F04AtanDown_exact q11EdgeS005G020082F04AtanUp_exact q11EdgeS005G020082F04AtanH0_exact q11EdgeS005G020082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F04AtanDown = N3.frac (-30766604585) (549755813888) := by simp only [q11EdgeS005G020082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F04AtanUp = N3.frac (-61533209169) (1099511627776) := by simp only [q11EdgeS005G020082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F04AtanH0 = N3.frac (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69e53afc463998aa
  have hBridge7 : q11EdgeS005G020082F04AtanP6 = N3.frac (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1020439de9757dcd
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-30766604585 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-30766604585 : Int) * (1745736758879295791240315710763861583801050279406714297237227128992868070510929910027326626024817550313772271168872026257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-53710392569938781352345500183634957656478755254210147177163925019558361210481679462460384847547731967272174146790081392316856588345 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanH0) = N3.frac (-53710392569938781352345500183634957656478755254210147177163925019558361210481679462460384847547731967272174146790081392316856588345) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082F04AtanDown) = N3.frac (30766604585) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30766604585) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30766604585 : Int) * (719374169704527830597406218388929211086089268530468374017240358830250843631330988531028471597216697844673625147931191650390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) = N3.frac (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) / (13 : Rat)) = N3.frac (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-53710392569938781352345500183634957656478755254210147177163925019558361210481679462460384847547731967272174146790081392316856588345 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanH0) - (((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) / (13 : Rat))) = N3.frac (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-53710392569938781352345500183634957656478755254210147177163925019558361210481679462460384847547731967272174146790081392316856588345 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (22132700627961894048118261447792340779041706918888804488236322093033840842367826041391322989008469529146495173304911104295421920166015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-211028611168169358087158803747960806247648340606963262172964146522538433216074329903823928134479435022347510430506014194324568730518174999359364484224807715 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanH0) + (((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) / (13 : Rat))) = N3.frac (-211028611168169358087158803747960806247648340606963262172964146522538433216074329903823928134479435022347510430506014194324568730518174999359364484224807715) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-61533209169 : Int) * 549755813888 - (-30766604585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082F04AtanUp - q11EdgeS005G020082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-211028611168169358087158803747960806247648340606963262172964146522538433216074329903823928134479435022347510430506014194324568730518174999359364484224807715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanH0) + (((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F04AtanUp - q11EdgeS005G020082F04AtanDown)) = N3.frac (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082F04AtanSeries.lo = N3.frac (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dd2b1bcc9b39dc0
  have hBridge53 : q11EdgeS005G020082F04AtanSeries.hi = N3.frac (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a27e864efdcacd35
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanH0) - (((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) / (13 : Rat))) = q11EdgeS005G020082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082F04AtanDown * q11EdgeS005G020082F04AtanH0) + (((-q11EdgeS005G020082F04AtanDown) * q11EdgeS005G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F04AtanUp - q11EdgeS005G020082F04AtanDown)) = q11EdgeS005G020082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2609d18dcf98a4f6 : q11EdgeS005G020082F04AtanShifted.lo = N3.frac (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_808f358a16c815c4 : q11EdgeS005G020082F04AtanShifted.hi = N3.frac (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanShifted_exact : atanS q11EdgeS005G020082F04AtanReduced = q11EdgeS005G020082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082F04AtanReduced q11EdgeS005G020082F04AtanRatio q11EdgeS005G020082F04AtanIndex q11EdgeS005G020082F04AtanSeries q11EdgeS005G020082F04AtanShifted
    q11EdgeS005G020082F04AtanIndex_exact q11EdgeS005G020082F04AtanRatio_exact q11EdgeS005G020082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F04AtanSeries.lo = N3.frac (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dd2b1bcc9b39dc0
  have hBridge9 : q11EdgeS005G020082F04AtanSeries.hi = N3.frac (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a27e864efdcacd35
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-211028611168169388763081874103145956939558707247147581924769936102421453911616750848727335656286328390721173196244781591366878931124965552814145834322463965 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G020082F04AtanSeries.lo) = N3.frac (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-211028611164736273042017595982761000407413155640106680060260444728337976056740226632946576026122032961495581821109178156425062838713354343488428429253571363 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G020082F04AtanSeries.hi) = N3.frac (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082F04AtanShifted.lo = N3.frac (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2609d18dcf98a4f6
  have hBridge21 : q11EdgeS005G020082F04AtanShifted.hi = N3.frac (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_808f358a16c815c4
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G020082F04AtanSeries.lo) = q11EdgeS005G020082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G020082F04AtanSeries.hi) = q11EdgeS005G020082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d90895054fc9a535 : q11EdgeS005G020082F04AtanPositive.lo = N3.frac (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1a68d3ccde0dbb1 : q11EdgeS005G020082F04AtanPositive.hi = N3.frac (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F04AtanPositive_exact : atanP q11EdgeS005G020082F04AtanMagnitude = q11EdgeS005G020082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082F04AtanMagnitude q11EdgeS005G020082F04AtanReduced q11EdgeS005G020082F04AtanShifted q11EdgeS005G020082F04AtanPositive
    q11EdgeS005G020082F04AtanReduced_exact q11EdgeS005G020082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F04AtanMagnitude = N3.frac (115326234294284421375101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 22068663097650000000000 < (115326234294284421375101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G020082F04AtanShifted.lo = N3.frac (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2609d18dcf98a4f6
  have hBridge24 : q11EdgeS005G020082F04AtanShifted.hi = N3.frac (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_808f358a16c815c4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (340317008551055774980082286522283726900371266746909134056732631983245003974925787562408514995431684009296934080650588731293626692558920635854911810982960051062250728818049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F04AtanShifted.hi) = N3.frac (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (340317008549418737832267673192902613794824100371942903139916234415762636291934284308859728169609053139502519216040295583159617018695633896822853476293965515835207674002047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F04AtanShifted.lo) = N3.frac (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G020082F04AtanPositive.lo = N3.frac (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d90895054fc9a535
  have hBridge46 : q11EdgeS005G020082F04AtanPositive.hi = N3.frac (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1a68d3ccde0dbb1
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F04AtanShifted.hi) = q11EdgeS005G020082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F04AtanShifted.lo) = q11EdgeS005G020082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G020082F04AtanValue_exact : atanI q11EdgeS005G020082F04AtanArgument = q11EdgeS005G020082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082F04AtanArgument q11EdgeS005G020082F04AtanMagnitude q11EdgeS005G020082F04AtanPositive q11EdgeS005G020082F04AtanValue
    q11EdgeS005G020082F04AtanMagnitude_exact q11EdgeS005G020082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F04AtanArgument = N3.frac (115326234294284421375101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 22068663097650000000000 ≤ (115326234294284421375101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F04AtanPositive.lo = N3.frac (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d90895054fc9a535
  have hBridge10 : q11EdgeS005G020082F04AtanPositive.hi = N3.frac (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1a68d3ccde0dbb1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1519221026799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 685017120484524499259615892902739670406074298746910361778465860519069837805807160223833695096006505823799128903621668687047473350399238520906352283792551962030907857043456 rfl
  have hInt13 : (2486999028858672854167008610433941670674022387297515494591678296565658457229261425890790453229652221201479045655415462832455056835240407416770060354375309497702998261922431 : Int) * 1099511627776 < ((1519221026799 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1114908171662469037541459911462484985497229423958288044499303422633888497875938021962651916583929440939649243734634476315518338674862083867853212233583448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G020082F04AtanPositive.lo) = N3.frac (1519221026799) 1099511627776 := root129_rdn_cert (1519221026799 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1519221026801 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 685033217356150724545060673451957498414067747522860915690167623988192202219097995804330481094056725756511885181203992271771114252740408736142534963867942237953751030693887 rfl
  have hInt17 : (2486999028860309891323822850224057751463574932694307848788011212746666816943641775560104031733883577982205888578425435714406308372294974880814947749190610644873839139325313 : Int) * 1099511627776 ≤ (1519221026801 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1114892074790842812256015130913267157489235975182337490587601659164766133462647186382155130585879221006936487457052152730794697772520913652617029553508057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G020082F04AtanPositive.hi) = N3.frac (1519221026801) 1099511627776 := root129_rup_cert (1519221026801 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082F04AtanValue.lo = N3.frac (1519221026799) (1099511627776) := by simp only [q11EdgeS005G020082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082F04AtanValue.hi = N3.frac (1519221026801) (1099511627776) := by simp only [q11EdgeS005G020082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1519221026799 : Int) * 1099511627776 = (1519221026799 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082F04AtanPositive.lo) = q11EdgeS005G020082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1519221026801 : Int) * 1099511627776 = (1519221026801 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082F04AtanPositive.hi) = q11EdgeS005G020082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082F04 : EV := ⟨⟨((73118597577 : Rat) / 17179869184), ((146237195155 : Rat) / 34359738368)⟩, ⟨((55167724005 : Rat) / 34359738368), ((882683584083 : Rat) / 549755813888)⟩, ⟨((1519221026799 : Rat) / 1099511627776), ((1519221026801 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082F04AtU_exact : edge q11EdgeS005G020082F04U q11EdgeS005G020082Y = q11EdgeS005G020082F04 := by
  refine q11Edge082_exact q11EdgeS005G020082F04U q11EdgeS005G020082Y q11EdgeS005G020082F04LogArgument q11EdgeS005G020082F04AtanArgument q11EdgeS005G020082F04LogValue q11EdgeS005G020082F04AtanValue q11EdgeS005G020082F04
    q11EdgeS005G020082F04LogArgument_exact q11EdgeS005G020082F04AtanArgument_exact q11EdgeS005G020082F04LogValue_exact q11EdgeS005G020082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F04U = N3.frac (115326234294284421375101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (115326234294284421375101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082F04LogValue.lo = N3.frac (55167724005) (17179869184) := by simp only [q11EdgeS005G020082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082F04LogValue.hi = N3.frac (882683584083) (274877906944) := by simp only [q11EdgeS005G020082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (55167724005 : Int) * (34359738368 : Int) = (55167724005 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) = N3.frac (55167724005) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (882683584083 : Int) * (549755813888 : Int) = (882683584083 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) = N3.frac (882683584083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082F04AtanValue.lo = N3.frac (1519221026799) (1099511627776) := by simp only [q11EdgeS005G020082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082F04AtanValue.hi = N3.frac (1519221026801) (1099511627776) := by simp only [q11EdgeS005G020082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((55167724005 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (20807985637 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) - (1 : Rat)) = N3.frac (20807985637) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (810004759244134865103392604160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (115326234294284421375101 : Int) * (20807985637 : Int) * (810004759244134865103392604160000 : Int) = (2399706626764767071165957397424337 : Int) * 23574241182188703245000 * 34359738368 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) - (1 : Rat))) = N3.frac (2399706626764767071165957397424337) (810004759244134865103392604160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (1519221026799 : Int) * (40500237962206743255169630208 : Int) = (52386214080145364068628671875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.lo) = N3.frac (52386214080145364068628671875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (810004759244134865103392604160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (810004759244134865103392604160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2399706626764767071165957397424337 : Int) * 40500237962206743255169630208 + (52386214080145364068628671875 : Int) * 810004759244134865103392604160000) * (810004759244134865103392604160000 : Int) = (3447430908367674352538530834924337 : Int) * 810004759244134865103392604160000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.lo)) = N3.frac (3447430908367674352538530834924337) (810004759244134865103392604160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((882683584083 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (332927770195 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) - (1 : Rat)) = N3.frac (332927770195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2592015229581231568330856333312000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (115326234294284421375101 : Int) * (332927770195 : Int) * (2592015229581231568330856333312000 : Int) = (7679061205716450368307634324582939 : Int) * 23574241182188703245000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) - (1 : Rat))) = N3.frac (7679061205716450368307634324582939) (2592015229581231568330856333312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (1519221026801 : Int) * (40500237962206743255169630208 : Int) = (52386214080214328640808828125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.hi) = N3.frac (52386214080214328640808828125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2592015229581231568330856333312000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2592015229581231568330856333312000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7679061205716450368307634324582939 : Int) * 40500237962206743255169630208 + (52386214080214328640808828125 : Int) * 2592015229581231568330856333312000) * (2592015229581231568330856333312000 : Int) = (11031778906850167401319399324582939 : Int) * 2592015229581231568330856333312000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.hi)) = N3.frac (11031778906850167401319399324582939) (2592015229581231568330856333312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (810004759244134865103392604160000 : Nat) := by decide +kernel
  have hInt79 : (4679590244928 : Int) * 810004759244134865103392604160000 ≤ (3447430908367674352538530834924337 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3447430908367674352538530834924337 : Int) * 1099511627776 < ((4679590244928 : Int)+1) * 810004759244134865103392604160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.lo))) = N3.frac (4679590244928) 1099511627776 := root129_rdn_cert (4679590244928 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2592015229581231568330856333312000 : Nat) := by decide +kernel
  have hInt83 : ((4679590244960 : Int)-1) * 2592015229581231568330856333312000 < (11031778906850167401319399324582939 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (11031778906850167401319399324582939 : Int) * 1099511627776 ≤ (4679590244960 : Int) * 2592015229581231568330856333312000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.hi))) = N3.frac (4679590244960) 1099511627776 := root129_rup_cert (4679590244960 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082F04.g.lo = N3.frac (73118597577) (17179869184) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4679590244928 : Int) * 17179869184 = (73118597577 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.lo))) = q11EdgeS005G020082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082F04.g.hi = N3.frac (146237195155) (34359738368) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4679590244960 : Int) * 34359738368 = (146237195155 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F04AtanValue.hi))) = q11EdgeS005G020082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082F04.l.lo = N3.frac (55167724005) (34359738368) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (55167724005 : Int) * 34359738368 = (55167724005 : Int) * 34359738368 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.lo) = q11EdgeS005G020082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082F04.l.hi = N3.frac (882683584083) (549755813888) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (882683584083 : Int) * 549755813888 = (882683584083 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F04LogValue.hi) = q11EdgeS005G020082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082F04.a.lo = N3.frac (1519221026799) (1099511627776) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1519221026799 : Int) * 1099511627776 = (1519221026799 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082F04AtanValue.lo = q11EdgeS005G020082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082F04.a.hi = N3.frac (1519221026801) (1099511627776) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1519221026801 : Int) * 1099511627776 = (1519221026801 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082F04AtanValue.hi = q11EdgeS005G020082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082F04_exact : edge (q11EdgeS005G020082X + frequencyEdge 4) q11EdgeS005G020082Y = q11EdgeS005G020082F04 := by
  rw [q11EdgeS005G020082F04U_exact]
  exact q11EdgeS005G020082F04AtU_exact

end Li2Lean.P0.Q11Data
end
