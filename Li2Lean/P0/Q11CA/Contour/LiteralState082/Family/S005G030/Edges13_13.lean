/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G030.Coordinates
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

def q11EdgeS005G030082F04U : Rat := ((105040084658423411151461 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082F04LogArgument : Rat := ((11178704338568815142571794302773857529882434521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082F04AtanArgument : Rat := ((105040084658423411151461 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082F04U_exact : q11EdgeS005G030082X + frequencyEdge 4 = q11EdgeS005G030082F04U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 2 + (9 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (105040084658423411151461 : Int) * 23413567211923171445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X + frequencyEdge 4) = N3.frac (105040084658423411151461) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082F04U = N3.frac (105040084658423411151461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (105040084658423411151461 : Int) * 23413567211923171445000 = (105040084658423411151461 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X + frequencyEdge 4) = q11EdgeS005G030082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082F04LogArgument_exact : q11EdgeS005G030082F04U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082F04LogArgument := by
  have hBridge1 : q11EdgeS005G030082F04U = N3.frac (105040084658423411151461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (105040084658423411151461 : Int) * (105040084658423411151461 : Int) * (548195129587243791871419225306863388025000000 : Int) = (11033419385048757263353388677773857529882434521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04U * q11EdgeS005G030082F04U) = N3.frac (11033419385048757263353388677773857529882434521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04U ^ 2) = (q11EdgeS005G030082F04U * q11EdgeS005G030082F04U) := pow_two q11EdgeS005G030082F04U
  have hBridge8 : (q11EdgeS005G030082F04U ^ 2) = N3.frac (11033419385048757263353388677773857529882434521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * (2410684164465000000 : Int) * (21927805183489751674856769012274535521 : Int) = (5811398140802315168736225000000000000 : Int) * 4682713442384634289 * 4682713442384634289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G030082Y * q11EdgeS005G030082Y) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G030082Y ^ 2) = (q11EdgeS005G030082Y * q11EdgeS005G030082Y) := pow_two q11EdgeS005G030082Y
  have hBridge16 : (q11EdgeS005G030082Y ^ 2) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := hBridge15.trans hBridge14
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((11033419385048757263353388677773857529882434521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (11178704338568815142571794302773857529882434521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082F04U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (11178704338568815142571794302773857529882434521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082F04LogArgument = N3.frac (11178704338568815142571794302773857529882434521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11178704338568815142571794302773857529882434521 : Int) * 548195129587243791871419225306863388025000000 = (11178704338568815142571794302773857529882434521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082F04U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082F04AtanArgument_exact : q11EdgeS005G030082F04U / q11EdgeS005G030082Y = q11EdgeS005G030082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G030082F04U = N3.frac (105040084658423411151461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (105040084658423411151461 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (105040084658423411151461 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04U / q11EdgeS005G030082Y) = N3.frac (105040084658423411151461) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082F04AtanArgument = N3.frac (105040084658423411151461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105040084658423411151461 : Int) * 12053420822325000000000 = (105040084658423411151461 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F04U / q11EdgeS005G030082Y) = q11EdgeS005G030082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082F04LogK : Int := 4
def q11EdgeS005G030082F04LogDown : Rat := ((700658097155 : Rat) / 549755813888)
def q11EdgeS005G030082F04LogUp : Rat := ((1401316194311 : Rat) / 1099511627776)
def q11EdgeS005G030082F04LogY : Rat := ((150902283267 : Rat) / 1250413911043)
theorem q11EdgeS005G030082F04LogK_exact : logRed q11EdgeS005G030082F04LogArgument = q11EdgeS005G030082F04LogK := by
  have hBridge1 : q11EdgeS005G030082F04LogArgument = N3.frac (11178704338568815142571794302773857529882434521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (191824284534094086300275296634018218678747881 : Int) * 11178704338568815142571794302773857529882434521 + (-3911649057113465895847924567747059540524213930 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082F04LogArgument.num = (11178704338568815142571794302773857529882434521 : Int) ∧ q11EdgeS005G030082F04LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (191824284534094086300275296634018218678747881) (-3911649057113465895847924567747059540524213930) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 11178704338568815142571794302773857529882434521 := by decide +kernel
  have hInt6 : (11178704338568815142571794302773857529882434521 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11178704338568815142571794302773857529882434521 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8771122073395900669942707604909814208400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11178704338568815142571794302773857529882434521 : Int) * 1 * (8771122073395900669942707604909814208400000000 : Int) = (11178704338568815142571794302773857529882434521 : Int) * 548195129587243791871419225306863388025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F04LogArgument / pow2z (4 : Int)) = N3.frac (11178704338568815142571794302773857529882434521) (8771122073395900669942707604909814208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8771122073395900669942707604909814208400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (11178704338568815142571794302773857529882434521 : Int) * 3 ≤ (4 : Int) * 8771122073395900669942707604909814208400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8771122073395900669942707604909814208400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8771122073395900669942707604909814208400000000 ≤ (11178704338568815142571794302773857529882434521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11178704338568815142571794302773857529882434521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G030082F04LogDown_exact : rdn (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK) = q11EdgeS005G030082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogArgument = N3.frac (11178704338568815142571794302773857529882434521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8771122073395900669942707604909814208400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11178704338568815142571794302773857529882434521 : Int) * 1 * (8771122073395900669942707604909814208400000000 : Int) = (11178704338568815142571794302773857529882434521 : Int) * 548195129587243791871419225306863388025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK) = N3.frac (11178704338568815142571794302773857529882434521) (8771122073395900669942707604909814208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8771122073395900669942707604909814208400000000 : Nat) := by decide +kernel
  have hInt17 : (1401316194310 : Int) * 8771122073395900669942707604909814208400000000 ≤ (11178704338568815142571794302773857529882434521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11178704338568815142571794302773857529882434521 : Int) * 1099511627776 < ((1401316194310 : Int)+1) * 8771122073395900669942707604909814208400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK)) = N3.frac (1401316194310) 1099511627776 := root129_rdn_cert (1401316194310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F04LogDown = N3.frac (700658097155) (549755813888) := by simp only [q11EdgeS005G030082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1401316194310 : Int) * 549755813888 = (700658097155 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK)) = q11EdgeS005G030082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F04LogUp_exact : rup (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK) = q11EdgeS005G030082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogArgument = N3.frac (11178704338568815142571794302773857529882434521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8771122073395900669942707604909814208400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11178704338568815142571794302773857529882434521 : Int) * 1 * (8771122073395900669942707604909814208400000000 : Int) = (11178704338568815142571794302773857529882434521 : Int) * 548195129587243791871419225306863388025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK) = N3.frac (11178704338568815142571794302773857529882434521) (8771122073395900669942707604909814208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8771122073395900669942707604909814208400000000 : Nat) := by decide +kernel
  have hInt17 : ((1401316194311 : Int)-1) * 8771122073395900669942707604909814208400000000 < (11178704338568815142571794302773857529882434521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11178704338568815142571794302773857529882434521 : Int) * 1099511627776 ≤ (1401316194311 : Int) * 8771122073395900669942707604909814208400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK)) = N3.frac (1401316194311) 1099511627776 := root129_rup_cert (1401316194311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F04LogUp = N3.frac (1401316194311) (1099511627776) := by simp only [q11EdgeS005G030082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1401316194311 : Int) * 1099511627776 = (1401316194311 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082F04LogArgument / pow2z q11EdgeS005G030082F04LogK)) = q11EdgeS005G030082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F04LogY_exact : logCoordinate q11EdgeS005G030082F04LogDown = q11EdgeS005G030082F04LogY := by
  have hBridge1 : q11EdgeS005G030082F04LogDown = N3.frac (700658097155) (549755813888) := by simp only [q11EdgeS005G030082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((700658097155 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (150902283267 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082F04LogDown - (1 : Rat)) = N3.frac (150902283267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((700658097155 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1250413911043 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F04LogDown + (1 : Rat)) = N3.frac (1250413911043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (150902283267 : Int) * 549755813888 * (1250413911043 : Int) = (150902283267 : Int) * 549755813888 * (1250413911043 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082F04LogDown - (1 : Rat)) / (q11EdgeS005G030082F04LogDown + (1 : Rat))) = N3.frac (150902283267) (1250413911043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082F04LogDown = ((q11EdgeS005G030082F04LogDown - (1 : Rat)) / (q11EdgeS005G030082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082F04LogDown = N3.frac (150902283267) (1250413911043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150902283267 : Int) * 1250413911043 = (150902283267 : Int) * 1250413911043 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082F04LogDown = q11EdgeS005G030082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082F04LogH0 : Rat := ((3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748 : Rat) / 3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865)
def q11EdgeS005G030082F04LogH1 : Rat := ((2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241 : Rat) / 6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155)
def q11EdgeS005G030082F04LogH2 : Rat := ((297412595018434804608610703307402048975439440415705341465136546087407932768 : Rat) / 1471578754785571882283841756681332996651429116906390707303676844160323403865)
def q11EdgeS005G030082F04LogH3 : Rat := ((27199298986635796778808624953967185558452985509991 : Rat) / 188237398312430651223501324367720686994204599363677)
def q11EdgeS005G030082F04LogH4 : Rat := ((17403827930085111864565940 : Rat) / 154789959944055300217437051)
def q11EdgeS005G030082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F04LogP1 : Rat := ((22771499095193908193289 : Rat) / 1563534948929851517347849)
def q11EdgeS005G030082F04LogP2 : Rat := ((518541171042416979521024697534334604184637521 : Rat) / 2444641536525073392513004212567801129794864926801)
def q11EdgeS005G030082F04LogP3 : Rat := ((11807959807213187837398444834658447582306487038496779495666469796569 : Rat) / 3822282479962524369568420147224241549743971732224391447542017777039801049)
def q11EdgeS005G030082F04LogP4 : Rat := ((268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441 : Rat) / 5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601)
def q11EdgeS005G030082F04LogP5 : Rat := ((6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449 : Rat) / 9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249)
def q11EdgeS005G030082F04LogP6 : Rat := ((139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761 : Rat) / 14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401)
theorem q11EdgeS005G030082F04LogH6_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 6 0 = q11EdgeS005G030082F04LogH6 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082F04LogH5_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 5 1 = q11EdgeS005G030082F04LogH5 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22771499095193908193289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1563534948929851517347849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH6)) = q11EdgeS005G030082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 5 0 q11EdgeS005G030082F04LogH6 q11EdgeS005G030082F04LogH5 q11EdgeS005G030082F04LogH6_exact hBridge32
theorem q11EdgeS005G030082F04LogH4_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 4 2 = q11EdgeS005G030082F04LogH4 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH4 = N3.frac (17403827930085111864565940) (154789959944055300217437051) := by simp only [q11EdgeS005G030082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17198884438228366690826339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22771499095193908193289 : Int) * (1 : Int) * (17198884438228366690826339 : Int) = (22771499095193908193289 : Int) * 1563534948929851517347849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH5) = N3.frac (22771499095193908193289) (17198884438228366690826339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17198884438228366690826339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (154789959944055300217437051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17198884438228366690826339 + (22771499095193908193289 : Int) * 9) * (154789959944055300217437051 : Int) = (17403827930085111864565940 : Int) * 9 * 17198884438228366690826339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH5)) = N3.frac (17403827930085111864565940) (154789959944055300217437051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154789959944055300217437051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (154789959944055300217437051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17403827930085111864565940 : Int) * 154789959944055300217437051 = (17403827930085111864565940 : Int) * 154789959944055300217437051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH5)) = q11EdgeS005G030082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 4 1 q11EdgeS005G030082F04LogH5 q11EdgeS005G030082F04LogH4 q11EdgeS005G030082F04LogH5_exact hBridge32
theorem q11EdgeS005G030082F04LogH3_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 3 3 = q11EdgeS005G030082F04LogH3 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH3 = N3.frac (27199298986635796778808624953967185558452985509991) (188237398312430651223501324367720686994204599363677) := by simp only [q11EdgeS005G030082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F04LogH4 = N3.frac (17403827930085111864565940) (154789959944055300217437051) := by simp only [q11EdgeS005G030082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (154789959944055300217437051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26891056901775807317643046338245812427743514194811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22771499095193908193289 : Int) * (17403827930085111864565940 : Int) * (26891056901775807317643046338245812427743514194811 : Int) = (44034583551427065880796945103053304387067330740 : Int) * 1563534948929851517347849 * 154789959944055300217437051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH4) = N3.frac (44034583551427065880796945103053304387067330740) (26891056901775807317643046338245812427743514194811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26891056901775807317643046338245812427743514194811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (188237398312430651223501324367720686994204599363677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26891056901775807317643046338245812427743514194811 + (44034583551427065880796945103053304387067330740 : Int) * 7) * (188237398312430651223501324367720686994204599363677 : Int) = (27199298986635796778808624953967185558452985509991 : Int) * 7 * 26891056901775807317643046338245812427743514194811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH4)) = N3.frac (27199298986635796778808624953967185558452985509991) (188237398312430651223501324367720686994204599363677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188237398312430651223501324367720686994204599363677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (188237398312430651223501324367720686994204599363677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27199298986635796778808624953967185558452985509991 : Int) * 188237398312430651223501324367720686994204599363677 = (27199298986635796778808624953967185558452985509991 : Int) * 188237398312430651223501324367720686994204599363677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH4)) = q11EdgeS005G030082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 3 2 q11EdgeS005G030082F04LogH4 q11EdgeS005G030082F04LogH3 q11EdgeS005G030082F04LogH4_exact hBridge32
theorem q11EdgeS005G030082F04LogH2_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 2 4 = q11EdgeS005G030082F04LogH2 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH2 = N3.frac (297412595018434804608610703307402048975439440415705341465136546087407932768) (1471578754785571882283841756681332996651429116906390707303676844160323403865) := by simp only [q11EdgeS005G030082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F04LogH3 = N3.frac (27199298986635796778808624953967185558452985509991) (188237398312430651223501324367720686994204599363677) := by simp only [q11EdgeS005G030082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (188237398312430651223501324367720686994204599363677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (294315750957114376456768351336266599330285823381278141460735368832064680773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22771499095193908193289 : Int) * (27199298986635796778808624953967185558452985509991 : Int) * (294315750957114376456768351336266599330285823381278141460735368832064680773 : Int) = (619368812264085630368470394227089929030723406885440000880235451068650399 : Int) * 1563534948929851517347849 * 188237398312430651223501324367720686994204599363677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH3) = N3.frac (619368812264085630368470394227089929030723406885440000880235451068650399) (294315750957114376456768351336266599330285823381278141460735368832064680773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (294315750957114376456768351336266599330285823381278141460735368832064680773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1471578754785571882283841756681332996651429116906390707303676844160323403865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 294315750957114376456768351336266599330285823381278141460735368832064680773 + (619368812264085630368470394227089929030723406885440000880235451068650399 : Int) * 5) * (1471578754785571882283841756681332996651429116906390707303676844160323403865 : Int) = (297412595018434804608610703307402048975439440415705341465136546087407932768 : Int) * 5 * 294315750957114376456768351336266599330285823381278141460735368832064680773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH3)) = N3.frac (297412595018434804608610703307402048975439440415705341465136546087407932768) (1471578754785571882283841756681332996651429116906390707303676844160323403865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1471578754785571882283841756681332996651429116906390707303676844160323403865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1471578754785571882283841756681332996651429116906390707303676844160323403865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (297412595018434804608610703307402048975439440415705341465136546087407932768 : Int) * 1471578754785571882283841756681332996651429116906390707303676844160323403865 = (297412595018434804608610703307402048975439440415705341465136546087407932768 : Int) * 1471578754785571882283841756681332996651429116906390707303676844160323403865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH3)) = q11EdgeS005G030082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 2 3 q11EdgeS005G030082F04LogH3 q11EdgeS005G030082F04LogH2 q11EdgeS005G030082F04LogH3_exact hBridge32
theorem q11EdgeS005G030082F04LogH1_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 1 5 = q11EdgeS005G030082F04LogH1 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH1 = N3.frac (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241) (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155) := by simp only [q11EdgeS005G030082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F04LogH2 = N3.frac (297412595018434804608610703307402048975439440415705341465136546087407932768) (1471578754785571882283841756681332996651429116906390707303676844160323403865) := by simp only [q11EdgeS005G030082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1471578754785571882283841756681332996651429116906390707303676844160323403865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2300864813209913622151150865000558715208710842166251801537318307810813351290371768878798248916036385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22771499095193908193289 : Int) * (297412595018434804608610703307402048975439440415705341465136546087407932768 : Int) * (2300864813209913622151150865000558715208710842166251801537318307810813351290371768878798248916036385 : Int) = (6772530638361560400422898194182110697296050842750704762385865423144926975755827799076169260793952 : Int) * 1563534948929851517347849 * 1471578754785571882283841756681332996651429116906390707303676844160323403865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH2) = N3.frac (6772530638361560400422898194182110697296050842750704762385865423144926975755827799076169260793952) (2300864813209913622151150865000558715208710842166251801537318307810813351290371768878798248916036385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2300864813209913622151150865000558715208710842166251801537318307810813351290371768878798248916036385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2300864813209913622151150865000558715208710842166251801537318307810813351290371768878798248916036385 + (6772530638361560400422898194182110697296050842750704762385865423144926975755827799076169260793952 : Int) * 3) * (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 : Int) = (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241 : Int) * 3 * 2300864813209913622151150865000558715208710842166251801537318307810813351290371768878798248916036385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH2)) = N3.frac (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241) (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241 : Int) * 6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 = (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241 : Int) * 6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH2)) = q11EdgeS005G030082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 1 4 q11EdgeS005G030082F04LogH2 q11EdgeS005G030082F04LogH1 q11EdgeS005G030082F04LogH2_exact hBridge32
theorem q11EdgeS005G030082F04LogH0_exact : hsum (q11EdgeS005G030082F04LogY ^ 2) 0 6 = q11EdgeS005G030082F04LogH0 := by
  have hBridge1 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge8 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F04LogH0 = N3.frac (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748) (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865) := by simp only [q11EdgeS005G030082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F04LogH1 = N3.frac (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241) (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155) := by simp only [q11EdgeS005G030082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22771499095193908193289 : Int) * (2321182405124998303352419559583105047300598994694503915824475904080248132217639252276026756698418241 : Int) * (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) = (17618934346027972837712720514106411063513662395471520586073236726476112336524976118276386400233143130793934851585463794883 : Int) * 1563534948929851517347849 * 6902594439629740866453452595001676145626132526498755404611954923432440053871115306636394746748109155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH1) = N3.frac (17618934346027972837712720514106411063513662395471520586073236726476112336524976118276386400233143130793934851585463794883) (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 + (17618934346027972837712720514106411063513662395471520586073236726476112336524976118276386400233143130793934851585463794883 : Int) * 1) * (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) = (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748 : Int) * 1 * 3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH1)) = N3.frac (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748) (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748 : Int) * 3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 = (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748 : Int) * 3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F04LogY ^ 2) * q11EdgeS005G030082F04LogH1)) = q11EdgeS005G030082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 0 5 q11EdgeS005G030082F04LogH1 q11EdgeS005G030082F04LogH0 q11EdgeS005G030082F04LogH1_exact hBridge32
theorem q11EdgeS005G030082F04LogP0_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F04LogP0 := by
  have hBridge1 : q11EdgeS005G030082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082F04LogP1_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F04LogP1 := by
  have hBridge1 : q11EdgeS005G030082F04LogP1 = N3.frac (22771499095193908193289) (1563534948929851517347849) := by simp only [q11EdgeS005G030082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge10 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22771499095193908193289 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1 * 1563534948929851517347849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogP0 * (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22771499095193908193289 : Int) * 1563534948929851517347849 = (22771499095193908193289 : Int) * 1563534948929851517347849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F04LogP0 * (q11EdgeS005G030082F04LogY ^ 2)) = q11EdgeS005G030082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 0 q11EdgeS005G030082F04LogP0 q11EdgeS005G030082F04LogP1 q11EdgeS005G030082F04LogP0_exact hBridge19
theorem q11EdgeS005G030082F04LogP2_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F04LogP2 := by
  have hBridge1 : q11EdgeS005G030082F04LogP2 = N3.frac (518541171042416979521024697534334604184637521) (2444641536525073392513004212567801129794864926801) := by simp only [q11EdgeS005G030082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F04LogP1 = N3.frac (22771499095193908193289) (1563534948929851517347849) := by simp only [q11EdgeS005G030082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge10 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge9.trans hBridge8
  have hInt11 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2444641536525073392513004212567801129794864926801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22771499095193908193289 : Int) * (22771499095193908193289 : Int) * (2444641536525073392513004212567801129794864926801 : Int) = (518541171042416979521024697534334604184637521 : Int) * 1563534948929851517347849 * 1563534948929851517347849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogP1 * (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (518541171042416979521024697534334604184637521) (2444641536525073392513004212567801129794864926801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2444641536525073392513004212567801129794864926801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2444641536525073392513004212567801129794864926801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (518541171042416979521024697534334604184637521 : Int) * 2444641536525073392513004212567801129794864926801 = (518541171042416979521024697534334604184637521 : Int) * 2444641536525073392513004212567801129794864926801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F04LogP1 * (q11EdgeS005G030082F04LogY ^ 2)) = q11EdgeS005G030082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 1 q11EdgeS005G030082F04LogP1 q11EdgeS005G030082F04LogP2 q11EdgeS005G030082F04LogP1_exact hBridge19
theorem q11EdgeS005G030082F04LogP3_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F04LogP3 := by
  have hBridge1 : q11EdgeS005G030082F04LogP3 = N3.frac (11807959807213187837398444834658447582306487038496779495666469796569) (3822282479962524369568420147224241549743971732224391447542017777039801049) := by simp only [q11EdgeS005G030082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F04LogP2 = N3.frac (518541171042416979521024697534334604184637521) (2444641536525073392513004212567801129794864926801) := by simp only [q11EdgeS005G030082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge10 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge9.trans hBridge8
  have hInt11 : (2444641536525073392513004212567801129794864926801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3822282479962524369568420147224241549743971732224391447542017777039801049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (518541171042416979521024697534334604184637521 : Int) * (22771499095193908193289 : Int) * (3822282479962524369568420147224241549743971732224391447542017777039801049 : Int) = (11807959807213187837398444834658447582306487038496779495666469796569 : Int) * 2444641536525073392513004212567801129794864926801 * 1563534948929851517347849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogP2 * (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (11807959807213187837398444834658447582306487038496779495666469796569) (3822282479962524369568420147224241549743971732224391447542017777039801049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3822282479962524369568420147224241549743971732224391447542017777039801049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3822282479962524369568420147224241549743971732224391447542017777039801049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11807959807213187837398444834658447582306487038496779495666469796569 : Int) * 3822282479962524369568420147224241549743971732224391447542017777039801049 = (11807959807213187837398444834658447582306487038496779495666469796569 : Int) * 3822282479962524369568420147224241549743971732224391447542017777039801049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F04LogP2 * (q11EdgeS005G030082F04LogY ^ 2)) = q11EdgeS005G030082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 2 q11EdgeS005G030082F04LogP2 q11EdgeS005G030082F04LogP3 q11EdgeS005G030082F04LogP2_exact hBridge19
theorem q11EdgeS005G030082F04LogP4_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F04LogP4 := by
  have hBridge1 : q11EdgeS005G030082F04LogP4 = N3.frac (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441) (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601) := by simp only [q11EdgeS005G030082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F04LogP3 = N3.frac (11807959807213187837398444834658447582306487038496779495666469796569) (3822282479962524369568420147224241549743971732224391447542017777039801049) := by simp only [q11EdgeS005G030082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge10 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge9.trans hBridge8
  have hInt11 : (3822282479962524369568420147224241549743971732224391447542017777039801049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11807959807213187837398444834658447582306487038496779495666469796569 : Int) * (22771499095193908193289 : Int) * (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 : Int) = (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441 : Int) * 3822282479962524369568420147224241549743971732224391447542017777039801049 * 1563534948929851517347849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogP3 * (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441) (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441 : Int) * 5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 = (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441 : Int) * 5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F04LogP3 * (q11EdgeS005G030082F04LogY ^ 2)) = q11EdgeS005G030082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 3 q11EdgeS005G030082F04LogP3 q11EdgeS005G030082F04LogP4 q11EdgeS005G030082F04LogP3_exact hBridge19
theorem q11EdgeS005G030082F04LogP5_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F04LogP5 := by
  have hBridge1 : q11EdgeS005G030082F04LogP5 = N3.frac (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449) (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249) := by simp only [q11EdgeS005G030082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F04LogP4 = N3.frac (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441) (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601) := by simp only [q11EdgeS005G030082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge10 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge9.trans hBridge8
  have hInt11 : (5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (268884946066041141464029531710436385298504061509845205471082980096865523368244382161025441 : Int) * (22771499095193908193289 : Int) * (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 : Int) = (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449 : Int) * 5976272242103671745847145103897555104438209979652602081915112487820294418936030568516359088093601 * 1563534948929851517347849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogP4 * (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449) (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449 : Int) * 9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 = (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449 : Int) * 9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F04LogP4 * (q11EdgeS005G030082F04LogY ^ 2)) = q11EdgeS005G030082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 4 q11EdgeS005G030082F04LogP4 q11EdgeS005G030082F04LogP5 q11EdgeS005G030082F04LogP4_exact hBridge19
theorem q11EdgeS005G030082F04LogP6_exact : (q11EdgeS005G030082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F04LogP6 := by
  have hBridge1 : q11EdgeS005G030082F04LogP6 = N3.frac (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761) (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401) := by simp only [q11EdgeS005G030082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F04LogP5 = N3.frac (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449) (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249) := by simp only [q11EdgeS005G030082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge10 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge9.trans hBridge8
  have hInt11 : (9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6122913306054118657175191702215509180755667994904265233496657739224632956521459439966954651984144399735874465449 : Int) * (22771499095193908193289 : Int) * (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 : Int) = (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761 : Int) * 9344110514848453626156116003260444855644379013447835882080075226136558261273271522881739087377544093276166520276988014249 * 1563534948929851517347849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F04LogP5 * (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761) (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761 : Int) * 14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 = (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761 : Int) * 14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F04LogP5 * (q11EdgeS005G030082F04LogY ^ 2)) = q11EdgeS005G030082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04LogY ^ 2) 5 q11EdgeS005G030082F04LogP5 q11EdgeS005G030082F04LogP6 q11EdgeS005G030082F04LogP5_exact hBridge19
def q11EdgeS005G030082F04LogPositive : QI := ⟨((3315175496515 : Rat) / 1099511627776), ((1657587748261 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082F04LogPositive_exact : logPos q11EdgeS005G030082F04LogArgument q11EdgeS005G030082F04LogK = q11EdgeS005G030082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082F04LogArgument q11EdgeS005G030082F04LogK q11EdgeS005G030082F04LogDown q11EdgeS005G030082F04LogUp q11EdgeS005G030082F04LogY q11EdgeS005G030082F04LogH0 q11EdgeS005G030082F04LogP6 q11EdgeS005G030082F04LogPositive
    q11EdgeS005G030082F04LogDown_exact q11EdgeS005G030082F04LogUp_exact q11EdgeS005G030082F04LogY_exact q11EdgeS005G030082F04LogH0_exact q11EdgeS005G030082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04LogDown = N3.frac (700658097155) (549755813888) := by simp only [q11EdgeS005G030082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F04LogUp = N3.frac (1401316194311) (1099511627776) := by simp only [q11EdgeS005G030082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F04LogY = N3.frac (150902283267) (1250413911043) := by simp only [q11EdgeS005G030082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082F04LogH0 = N3.frac (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748) (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865) := by simp only [q11EdgeS005G030082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F04LogP6 = N3.frac (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761) (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401) := by simp only [q11EdgeS005G030082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (700658097155 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1250413911043 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1250413911043 ≤ (150902283267 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (150902283267 : Int) * (3615101482562682618907817381769377680486599582572888335186902198789051042926734512427745935040587619042118045158225849280748 : Int) * (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) = (545527067960625593641844868704468912407096268607017952230733958989890524857851868121676848959802534030826780454118894943325082905643716 : Int) * 1250413911043 * 3597482548216654646070104661255271269423085920177416814600828962062574930590209536309469548640354475911324110306640385485865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0) = N3.frac (545527067960625593641844868704468912407096268607017952230733958989890524857851868121676848959802534030826780454118894943325082905643716) (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (545527067960625593641844868704468912407096268607017952230733958989890524857851868121676848959802534030826780454118894943325082905643716 : Int) * (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) = (1091054135921251187283689737408937824814192537214035904461467917979781049715703736243353697919605068061653560908237789886650165811287432 : Int) * 1 * 4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) = N3.frac (1091054135921251187283689737408937824814192537214035904461467917979781049715703736243353697919605068061653560908237789886650165811287432) (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18268351371287390595060015590848659200561721284172072556027082220778571269712672441026135474170654249543281277186621863088741827288540066295080588371042828243 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150902283267 : Int) * (139427914808762104079729625157922045003870719045838464484847312724225867997368635869609957377724470087364422828632783095048724244171761 : Int) * (18268351371287390595060015590848659200561721284172072556027082220778571269712672441026135474170654249543281277186621863088741827288540066295080588371042828243 : Int) = (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * 1250413911043 * 14609843356628465508750239402904722567691282038017367697369079741301519190181743840058990265862547388207353156593045674581623287204080269501500401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) = N3.frac (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187) (18268351371287390595060015590848659200561721284172072556027082220778571269712672441026135474170654249543281277186621863088741827288540066295080588371042828243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1250413911043 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (150902283267 : Int) * (150902283267 : Int) * (1563534948929851517347849 : Int) = (22771499095193908193289 : Int) * 1250413911043 * 1250413911043 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) = N3.frac (22771499095193908193289) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082F04LogY ^ 2) = (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogY) := pow_two q11EdgeS005G030082F04LogY
  have hBridge38 : (q11EdgeS005G030082F04LogY ^ 2) = N3.frac (22771499095193908193289) (1563534948929851517347849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1563534948929851517347849 - (22771499095193908193289 : Int) * 1) * (1563534948929851517347849 : Int) = (1540763449834657609154560 : Int) * 1 * 1563534948929851517347849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2)) = N3.frac (1540763449834657609154560) (1563534948929851517347849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18268351371287390595060015590848659200561721284172072556027082220778571269712672441026135474170654249543281277186621863088741827288540066295080588371042828243 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1563534948929851517347849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (18002289044374467156817806041126932351646060649334145166461436672677732804101375344845878366661931887442402235666885789365726299669790669598519763895498833920 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1540763449834657609154560 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * 1563534948929851517347849 * (18002289044374467156817806041126932351646060649334145166461436672677732804101375344845878366661931887442402235666885789365726299669790669598519763895498833920 : Int) = (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * 18268351371287390595060015590848659200561721284172072556027082220778571269712672441026135474170654249543281277186621863088741827288540066295080588371042828243 * (1540763449834657609154560 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))) = N3.frac (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187) (18002289044374467156817806041126932351646060649334145166461436672677732804101375344845878366661931887442402235666885789365726299669790669598519763895498833920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (18002289044374467156817806041126932351646060649334145166461436672677732804101375344845878366661931887442402235666885789365726299669790669598519763895498833920 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * (9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 : Int) = (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * 1 * 18002289044374467156817806041126932351646060649334145166461436672677732804101375344845878366661931887442402235666885789365726299669790669598519763895498833920 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2)))) = N3.frac (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187) (9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G030082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G030082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G030082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G030082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1401316194311 : Int) * 549755813888 - (700658097155 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082F04LogUp - q11EdgeS005G030082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1401316194310 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (700658097155 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1401316194310 : Int) = (1 : Int) * 1099511627776 * (700658097155 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082F04LogUp - q11EdgeS005G030082F04LogDown) / q11EdgeS005G030082F04LogDown) = N3.frac (1) (1401316194310) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1091054135921251187283689737408937824814192537214035904461467917979781049715703736243353697919605068061653560908237789886650165811287432 : Int) * 9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 - (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * 4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195) * (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) = (168105633440219761542502339513484382270619065251686497750306351701672230059083955447158285485934294933314844866541349524572610967867680716933937811745002163593 : Int) * 4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 * 9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) = N3.frac (168105633440219761542502339513484382270619065251686497750306351701672230059083955447158285485934294933314844866541349524572610967867680716933937811745002163593) (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((168105633440219761542502339513484382270619065251686497750306351701672230059083955447158285485934294933314844866541349524572610967867680716933937811745002163593 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920) * (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 : Int) = (199294468043246869116953232158618769704284071285623170812464882425046183713647809461826804058762435339947003326560650236391115266597708214407667964328919974748616095884909881 : Int) * 693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogK : Rat) * L2.lo)) = N3.frac (199294468043246869116953232158618769704284071285623170812464882425046183713647809461826804058762435339947003326560650236391115266597708214407667964328919974748616095884909881) (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1091054135921251187283689737408937824814192537214035904461467917979781049715703736243353697919605068061653560908237789886650165811287432 : Int) * 9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 + (21039990695798963163454296248352482044278021356902087925216748413954865385827871900617258665017174501000934371144305632931611571060977552224223187 : Int) * 4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195) * (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) = (168105633443459920109655379840656343892865347486505313039269273242155609314833004716575777758629352767727489739695493417728834035339148898877328354787532534391 : Int) * 4498342223024524960902156499440548417799232243723270267589813369322570591058548166621599334712097563242169312421308550429113626443907195 * 9001144522187233578408903020563466175823030324667072583230718336338866402050687672422939183330965943721201117833442894682863149834895334799259881947749416960 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) = N3.frac (168105633443459920109655379840656343892865347486505313039269273242155609314833004716575777758629352767727489739695493417728834035339148898877328354787532534391) (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1401316194310 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((168105633443459920109655379840656343892865347486505313039269273242155609314833004716575777758629352767727489739695493417728834035339148898877328354787532534391 : Int) * 1401316194310 + (1 : Int) * 693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920) * (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) = (168105633443954518067648500427229411177882205028924570556855197007236375194230995381874922831189494283242467444903465486207408801358175069548548634620725359223 : Int) * 693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 * 1401316194310 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogUp - q11EdgeS005G030082F04LogDown) / q11EdgeS005G030082F04LogDown)) = N3.frac (168105633443954518067648500427229411177882205028924570556855197007236375194230995381874922831189494283242467444903465486207408801358175069548548634620725359223) (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((168105633443954518067648500427229411177882205028924570556855197007236375194230995381874922831189494283242467444903465486207408801358175069548548634620725359223 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920) * (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 : Int) = (199294468043603043254823878962148384806042368434096111294480715196877849085617232868647960388593254579852731461367097596649306163374212231682232008616112410847494197580915399 : Int) * 693088128208416985537485532583386895538373334999364588908765311898092712957902950776566317116484377666532486073175102890580462537286940779543010909976705105920 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogUp - q11EdgeS005G030082F04LogDown) / q11EdgeS005G030082F04LogDown)) + ((q11EdgeS005G030082F04LogK : Rat) * L2.hi)) = N3.frac (199294468043603043254823878962148384806042368434096111294480715196877849085617232868647960388593254579852731461367097596649306163374212231682232008616112410847494197580915399) (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3315175496515 : Int) * 66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 ≤ (199294468043246869116953232158618769704284071285623170812464882425046183713647809461826804058762435339947003326560650236391115266597708214407667964328919974748616095884909881 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (199294468043246869116953232158618769704284071285623170812464882425046183713647809461826804058762435339947003326560650236391115266597708214407667964328919974748616095884909881 : Int) * 1099511627776 < ((3315175496515 : Int)+1) * 66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogK : Rat) * L2.lo))) = N3.frac (3315175496515) 1099511627776 := root129_rdn_cert (3315175496515 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3315175496522 : Int)-1) * 66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 < (199294468043603043254823878962148384806042368434096111294480715196877849085617232868647960388593254579852731461367097596649306163374212231682232008616112410847494197580915399 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (199294468043603043254823878962148384806042368434096111294480715196877849085617232868647960388593254579852731461367097596649306163374212231682232008616112410847494197580915399 : Int) * 1099511627776 ≤ (3315175496522 : Int) * 66098034687844942620991280802096070817792256832062205210567980947312613769331259801537162505768239752438782317464361466463133100250906064943600741384192000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogUp - q11EdgeS005G030082F04LogDown) / q11EdgeS005G030082F04LogDown)) + ((q11EdgeS005G030082F04LogK : Rat) * L2.hi))) = N3.frac (3315175496522) 1099511627776 := root129_rup_cert (3315175496522 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082F04LogPositive.lo = N3.frac (3315175496515) (1099511627776) := by simp only [q11EdgeS005G030082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082F04LogPositive.hi = N3.frac (1657587748261) (549755813888) := by simp only [q11EdgeS005G030082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3315175496515 : Int) * 1099511627776 = (3315175496515 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogK : Rat) * L2.lo))) = q11EdgeS005G030082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3315175496522 : Int) * 549755813888 = (1657587748261 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F04LogY * q11EdgeS005G030082F04LogP6) / ((1 : Rat) - (q11EdgeS005G030082F04LogY ^ 2))))) + ((q11EdgeS005G030082F04LogUp - q11EdgeS005G030082F04LogDown) / q11EdgeS005G030082F04LogDown)) + ((q11EdgeS005G030082F04LogK : Rat) * L2.hi))) = q11EdgeS005G030082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082F04LogValue : QI := ⟨((3315175496515 : Rat) / 1099511627776), ((1657587748261 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082F04LogValue_exact : logI q11EdgeS005G030082F04LogArgument = q11EdgeS005G030082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082F04LogArgument q11EdgeS005G030082F04LogK q11EdgeS005G030082F04LogPositive q11EdgeS005G030082F04LogValue q11EdgeS005G030082F04LogK_exact q11EdgeS005G030082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04LogArgument = N3.frac (11178704338568815142571794302773857529882434521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (11178704338568815142571794302773857529882434521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F04LogPositive.lo = N3.frac (3315175496515) (1099511627776) := by simp only [q11EdgeS005G030082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082F04LogPositive.hi = N3.frac (1657587748261) (549755813888) := by simp only [q11EdgeS005G030082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082F04LogValue.lo = N3.frac (3315175496515) (1099511627776) := by simp only [q11EdgeS005G030082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082F04LogValue.hi = N3.frac (1657587748261) (549755813888) := by simp only [q11EdgeS005G030082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3315175496515 : Int) * 1099511627776 = (3315175496515 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F04LogPositive.lo = q11EdgeS005G030082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1657587748261 : Int) * 549755813888 = (1657587748261 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082F04LogPositive.hi = q11EdgeS005G030082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082F04AtanMagnitude : Rat := ((105040084658423411151461 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082F04AtanReduced : Rat := ((12053420822325000000000 : Rat) / 105040084658423411151461)
def q11EdgeS005G030082F04AtanRatio : Rat := ((12053420822325000000000 : Rat) / 105040084658423411151461)
def q11EdgeS005G030082F04AtanDown : Rat := ((63084851805 : Rat) / 549755813888)
def q11EdgeS005G030082F04AtanUp : Rat := ((126169703611 : Rat) / 1099511627776)
def q11EdgeS005G030082F04AtanIndex : Nat := 0
theorem q11EdgeS005G030082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082F04AtanArgument = q11EdgeS005G030082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082F04AtanArgument = N3.frac (105040084658423411151461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12053420822325000000000 ≤ (105040084658423411151461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G030082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082F04AtanMagnitude = N3.frac (105040084658423411151461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (105040084658423411151461 : Int) * 12053420822325000000000 = (105040084658423411151461 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F04AtanArgument = q11EdgeS005G030082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082F04AtanMagnitude = q11EdgeS005G030082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G030082F04AtanMagnitude = N3.frac (105040084658423411151461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12053420822325000000000 < (105040084658423411151461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12053420822325000000000 * (105040084658423411151461 : Int) = (12053420822325000000000 : Int) * 1 * (105040084658423411151461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082F04AtanMagnitude) = N3.frac (12053420822325000000000) (105040084658423411151461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082F04AtanReduced = N3.frac (12053420822325000000000) (105040084658423411151461) := by simp only [q11EdgeS005G030082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12053420822325000000000 : Int) * 105040084658423411151461 = (12053420822325000000000 : Int) * 105040084658423411151461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082F04AtanMagnitude) = q11EdgeS005G030082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082F04AtanIndex_exact : atIdx q11EdgeS005G030082F04AtanReduced = q11EdgeS005G030082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G030082F04AtanReduced = N3.frac (12053420822325000000000) (105040084658423411151461) := by simp only [q11EdgeS005G030082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (105040084658423411151461 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (12053420822325000000000 : Int) * 8 < (1 : Int) * 105040084658423411151461 := by decide +kernel
  have hBridge13 : q11EdgeS005G030082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G030082F04AtanIndex]
theorem q11EdgeS005G030082F04AtanRatio_exact : (q11EdgeS005G030082F04AtanReduced - (q11EdgeS005G030082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082F04AtanReduced * ((q11EdgeS005G030082F04AtanIndex : Rat) / 4)) = q11EdgeS005G030082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G030082F04AtanReduced = N3.frac (12053420822325000000000) (105040084658423411151461) := by simp only [q11EdgeS005G030082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G030082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G030082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G030082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12053420822325000000000 : Int) * 1 - (0 : Int) * 105040084658423411151461) * (105040084658423411151461 : Int) = (12053420822325000000000 : Int) * 105040084658423411151461 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082F04AtanReduced - ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12053420822325000000000) (105040084658423411151461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12053420822325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 105040084658423411151461 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F04AtanReduced * ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082F04AtanReduced * ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (12053420822325000000000 : Int) * 1 * (105040084658423411151461 : Int) = (12053420822325000000000 : Int) * 105040084658423411151461 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082F04AtanReduced - ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F04AtanReduced * ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12053420822325000000000) (105040084658423411151461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082F04AtanRatio = N3.frac (12053420822325000000000) (105040084658423411151461) := by simp only [q11EdgeS005G030082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (105040084658423411151461 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (12053420822325000000000 : Int) * 105040084658423411151461 = (12053420822325000000000 : Int) * 105040084658423411151461 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082F04AtanReduced - ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F04AtanReduced * ((q11EdgeS005G030082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082F04AtanDown_exact : rdn q11EdgeS005G030082F04AtanRatio = q11EdgeS005G030082F04AtanDown := by
  have hBridge1 : q11EdgeS005G030082F04AtanRatio = N3.frac (12053420822325000000000) (105040084658423411151461) := by simp only [q11EdgeS005G030082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (105040084658423411151461 : Nat) := by decide +kernel
  have hInt3 : (126169703610 : Int) * 105040084658423411151461 ≤ (12053420822325000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12053420822325000000000 : Int) * 1099511627776 < ((126169703610 : Int)+1) * 105040084658423411151461 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082F04AtanRatio) = N3.frac (126169703610) 1099511627776 := root129_rdn_cert (126169703610 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126169703610 : Int) * 549755813888 = (63084851805 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082F04AtanRatio) = q11EdgeS005G030082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082F04AtanUp_exact : rup q11EdgeS005G030082F04AtanRatio = q11EdgeS005G030082F04AtanUp := by
  have hBridge1 : q11EdgeS005G030082F04AtanRatio = N3.frac (12053420822325000000000) (105040084658423411151461) := by simp only [q11EdgeS005G030082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (105040084658423411151461 : Nat) := by decide +kernel
  have hInt3 : ((126169703611 : Int)-1) * 105040084658423411151461 < (12053420822325000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12053420822325000000000 : Int) * 1099511627776 ≤ (126169703611 : Int) * 105040084658423411151461 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082F04AtanRatio) = N3.frac (126169703611) 1099511627776 := root129_rup_cert (126169703611 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F04AtanUp = N3.frac (126169703611) (1099511627776) := by simp only [q11EdgeS005G030082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (126169703611 : Int) * 1099511627776 = (126169703611 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082F04AtanRatio) = q11EdgeS005G030082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082F04AtanH0 : Rat := ((193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G030082F04AtanH1 : Rat := ((637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G030082F04AtanH2 : Rat := ((2105946780222928571783506474873893634393749874708739161482579418297734293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G030082F04AtanH3 : Rat := ((994602704350926849698578549384018940922332210871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G030082F04AtanH4 : Rat := ((3288728717194900924619759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G030082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F04AtanP1 : Rat := ((3979698527258811758025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G030082F04AtanP2 : Rat := ((15838000367865955273431729384441991151900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G030082F04AtanP3 : Rat := ((63030466738720661053932120268189294360969433376534270576346265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G030082F04AtanP4 : Rat := ((250842255652522134566584509216058101111145266057664790973173620699288441362549875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G030082F04AtanP5 : Rat := ((998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G030082F04AtanP6 : Rat := ((3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G030082F04AtanH6_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 6 0 = q11EdgeS005G030082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082F04AtanH5_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 5 1 = q11EdgeS005G030082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3979698527258811758025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH6)) = q11EdgeS005G030082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F04AtanDown ^ 2) 5 0 q11EdgeS005G030082F04AtanH6 q11EdgeS005G030082F04AtanH5 q11EdgeS005G030082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e2c51c05283b1dd : q11EdgeS005G030082F04AtanH4 = N3.frac (3288728717194900924619759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanH4_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 4 2 = q11EdgeS005G030082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH4 = N3.frac (3288728717194900924619759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e2c51c05283b1dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3979698527258811758025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3979698527258811758025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH5) = N3.frac (-3979698527258811758025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3979698527258811758025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288728717194900924619759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH5)) = N3.frac (3288728717194900924619759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288728717194900924619759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288728717194900924619759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH5)) = q11EdgeS005G030082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F04AtanDown ^ 2) 4 1 q11EdgeS005G030082F04AtanH5 q11EdgeS005G030082F04AtanH4 q11EdgeS005G030082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47bcc7deb62868a8 : q11EdgeS005G030082F04AtanH3 = N3.frac (994602704350926849698578549384018940922332210871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanH3_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 3 3 = q11EdgeS005G030082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH3 = N3.frac (994602704350926849698578549384018940922332210871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_47bcc7deb62868a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F04AtanH4 = N3.frac (3288728717194900924619759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e2c51c05283b1dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3979698527258811758025 : Int) * (3288728717194900924619759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1454238759152700938064967586917947870160201775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH4) = N3.frac (-1454238759152700938064967586917947870160201775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1454238759152700938064967586917947870160201775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994602704350926849698578549384018940922332210871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH4)) = N3.frac (994602704350926849698578549384018940922332210871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994602704350926849698578549384018940922332210871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994602704350926849698578549384018940922332210871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH4)) = q11EdgeS005G030082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F04AtanDown ^ 2) 3 2 q11EdgeS005G030082F04AtanH4 q11EdgeS005G030082F04AtanH3 q11EdgeS005G030082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b88ca8aa7309e8bd : q11EdgeS005G030082F04AtanH2 = N3.frac (2105946780222928571783506474873893634393749874708739161482579418297734293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanH2_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 2 4 = q11EdgeS005G030082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH2 = N3.frac (2105946780222928571783506474873893634393749874708739161482579418297734293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b88ca8aa7309e8bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F04AtanH3 = N3.frac (994602704350926849698578549384018940922332210871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_47bcc7deb62868a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3979698527258811758025 : Int) * (994602704350926849698578549384018940922332210871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3958218917713014949279666141486040992238337743947979501495608526489775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH3) = N3.frac (-3958218917713014949279666141486040992238337743947979501495608526489775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3958218917713014949279666141486040992238337743947979501495608526489775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2105946780222928571783506474873893634393749874708739161482579418297734293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH3)) = N3.frac (2105946780222928571783506474873893634393749874708739161482579418297734293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2105946780222928571783506474873893634393749874708739161482579418297734293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2105946780222928571783506474873893634393749874708739161482579418297734293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH3)) = q11EdgeS005G030082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F04AtanDown ^ 2) 2 3 q11EdgeS005G030082F04AtanH3 q11EdgeS005G030082F04AtanH2 q11EdgeS005G030082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4013e3c2eadad3e : q11EdgeS005G030082F04AtanH1 = N3.frac (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanH1_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 1 5 = q11EdgeS005G030082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH1 = N3.frac (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4013e3c2eadad3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F04AtanH2 = N3.frac (2105946780222928571783506474873893634393749874708739161482579418297734293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b88ca8aa7309e8bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3979698527258811758025 : Int) * (2105946780222928571783506474873893634393749874708739161482579418297734293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1676206659947725071449923785205577745602513163215821361024985742874896151590160975249132090265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH2) = N3.frac (-1676206659947725071449923785205577745602513163215821361024985742874896151590160975249132090265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1676206659947725071449923785205577745602513163215821361024985742874896151590160975249132090265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH2)) = N3.frac (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH2)) = q11EdgeS005G030082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F04AtanDown ^ 2) 1 4 q11EdgeS005G030082F04AtanH2 q11EdgeS005G030082F04AtanH1 q11EdgeS005G030082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e06c1ef41a67d06f : q11EdgeS005G030082F04AtanH0 = N3.frac (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanH0_exact : hsum (-q11EdgeS005G030082F04AtanDown ^ 2) 0 6 = q11EdgeS005G030082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge8 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (-3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F04AtanH0 = N3.frac (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e06c1ef41a67d06f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F04AtanH1 = N3.frac (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4013e3c2eadad3e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3979698527258811758025 : Int) * (637436230668243060506027851203193863733537180125439501877558651374152338440187807510846668940597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-845601342803938375020629440360632437158436117204238102863233328912177276673737781303381939226267685681783357954346975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH1) = N3.frac (-845601342803938375020629440360632437158436117204238102863233328912177276673737781303381939226267685681783357954346975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-845601342803938375020629440360632437158436117204238102863233328912177276673737781303381939226267685681783357954346975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH1)) = N3.frac (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F04AtanDown ^ 2)) * q11EdgeS005G030082F04AtanH1)) = q11EdgeS005G030082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F04AtanDown ^ 2) 0 5 q11EdgeS005G030082F04AtanH1 q11EdgeS005G030082F04AtanH0 q11EdgeS005G030082F04AtanH1_exact hBridge33
theorem q11EdgeS005G030082F04AtanP0_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbb1933445c5a6f5 : q11EdgeS005G030082F04AtanP1 = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanP1_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP1 = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cbb1933445c5a6f5
  have hBridge2 : q11EdgeS005G030082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge10 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3979698527258811758025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F04AtanP0 * (q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3979698527258811758025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3979698527258811758025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F04AtanP0 * (q11EdgeS005G030082F04AtanDown ^ 2)) = q11EdgeS005G030082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04AtanDown ^ 2) 0 q11EdgeS005G030082F04AtanP0 q11EdgeS005G030082F04AtanP1 q11EdgeS005G030082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c914ed6bac84cdde : q11EdgeS005G030082F04AtanP2 = N3.frac (15838000367865955273431729384441991151900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanP2_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP2 = N3.frac (15838000367865955273431729384441991151900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c914ed6bac84cdde
  have hBridge2 : q11EdgeS005G030082F04AtanP1 = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cbb1933445c5a6f5
  have hBridge3 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge10 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3979698527258811758025 : Int) * (3979698527258811758025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15838000367865955273431729384441991151900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F04AtanP1 * (q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (15838000367865955273431729384441991151900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15838000367865955273431729384441991151900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15838000367865955273431729384441991151900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F04AtanP1 * (q11EdgeS005G030082F04AtanDown ^ 2)) = q11EdgeS005G030082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04AtanDown ^ 2) 1 q11EdgeS005G030082F04AtanP1 q11EdgeS005G030082F04AtanP2 q11EdgeS005G030082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a5cacee1822c05c : q11EdgeS005G030082F04AtanP3 = N3.frac (63030466738720661053932120268189294360969433376534270576346265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanP3_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP3 = N3.frac (63030466738720661053932120268189294360969433376534270576346265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7a5cacee1822c05c
  have hBridge2 : q11EdgeS005G030082F04AtanP2 = N3.frac (15838000367865955273431729384441991151900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c914ed6bac84cdde
  have hBridge3 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge10 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15838000367865955273431729384441991151900625 : Int) * (3979698527258811758025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (63030466738720661053932120268189294360969433376534270576346265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F04AtanP2 * (q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (63030466738720661053932120268189294360969433376534270576346265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63030466738720661053932120268189294360969433376534270576346265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (63030466738720661053932120268189294360969433376534270576346265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F04AtanP2 * (q11EdgeS005G030082F04AtanDown ^ 2)) = q11EdgeS005G030082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04AtanDown ^ 2) 2 q11EdgeS005G030082F04AtanP2 q11EdgeS005G030082F04AtanP3 q11EdgeS005G030082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6bda245da3c3322c : q11EdgeS005G030082F04AtanP4 = N3.frac (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanP4_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP4 = N3.frac (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6bda245da3c3322c
  have hBridge2 : q11EdgeS005G030082F04AtanP3 = N3.frac (63030466738720661053932120268189294360969433376534270576346265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7a5cacee1822c05c
  have hBridge3 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge10 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63030466738720661053932120268189294360969433376534270576346265625 : Int) * (3979698527258811758025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F04AtanP3 * (q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F04AtanP3 * (q11EdgeS005G030082F04AtanDown ^ 2)) = q11EdgeS005G030082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04AtanDown ^ 2) 3 q11EdgeS005G030082F04AtanP3 q11EdgeS005G030082F04AtanP4 q11EdgeS005G030082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4bf9471ef842c3e : q11EdgeS005G030082F04AtanP5 = N3.frac (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanP5_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP5 = N3.frac (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4bf9471ef842c3e
  have hBridge2 : q11EdgeS005G030082F04AtanP4 = N3.frac (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6bda245da3c3322c
  have hBridge3 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge10 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250842255652522134566584509216058101111145266057664790973173620699288441362549875390625 : Int) * (3979698527258811758025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F04AtanP4 * (q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F04AtanP4 * (q11EdgeS005G030082F04AtanDown ^ 2)) = q11EdgeS005G030082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04AtanDown ^ 2) 4 q11EdgeS005G030082F04AtanP4 q11EdgeS005G030082F04AtanP5 q11EdgeS005G030082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13c8abc7b6d28008 : q11EdgeS005G030082F04AtanP6 = N3.frac (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanP6_exact : (q11EdgeS005G030082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G030082F04AtanP6 = N3.frac (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_13c8abc7b6d28008
  have hBridge2 : q11EdgeS005G030082F04AtanP5 = N3.frac (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4bf9471ef842c3e
  have hBridge3 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63084851805 : Int) * (63084851805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3979698527258811758025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F04AtanDown ^ 2) = (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanDown) := pow_two q11EdgeS005G030082F04AtanDown
  have hBridge10 : (q11EdgeS005G030082F04AtanDown ^ 2) = N3.frac (3979698527258811758025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (998276555394620687941917901920567707988381690321830377925242540390126135425402983431707521755967339853515625 : Int) * (3979698527258811758025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F04AtanP5 * (q11EdgeS005G030082F04AtanDown ^ 2)) = N3.frac (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F04AtanP5 * (q11EdgeS005G030082F04AtanDown ^ 2)) = q11EdgeS005G030082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F04AtanDown ^ 2) 5 q11EdgeS005G030082F04AtanP5 q11EdgeS005G030082F04AtanP6 q11EdgeS005G030082F04AtanP5_exact hBridge19
def q11EdgeS005G030082F04AtanSeries : QI := ⟨((47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Rat) / (1001 * 2 ^ 507)), ((47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G030082F04AtanShifted : QI := ⟨((47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Rat) / (1001 * 2 ^ 507)), ((47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G030082F04AtanPositive : QI := ⟨((58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G030082F04AtanValue : QI := ⟨((100093036065 : Rat) / 68719476736), ((800744288521 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_abdbdcd45e6236a8 : q11EdgeS005G030082F04AtanSeries.lo = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb3ac7c2f60386a7 : q11EdgeS005G030082F04AtanSeries.hi = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanSeries_exact : atser q11EdgeS005G030082F04AtanRatio = q11EdgeS005G030082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082F04AtanRatio q11EdgeS005G030082F04AtanDown q11EdgeS005G030082F04AtanUp q11EdgeS005G030082F04AtanH0 q11EdgeS005G030082F04AtanP6 q11EdgeS005G030082F04AtanSeries
    q11EdgeS005G030082F04AtanDown_exact q11EdgeS005G030082F04AtanUp_exact q11EdgeS005G030082F04AtanH0_exact q11EdgeS005G030082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04AtanDown = N3.frac (63084851805) (549755813888) := by simp only [q11EdgeS005G030082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F04AtanUp = N3.frac (126169703611) (1099511627776) := by simp only [q11EdgeS005G030082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F04AtanH0 = N3.frac (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e06c1ef41a67d06f
  have hBridge7 : q11EdgeS005G030082F04AtanP6 = N3.frac (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_13c8abc7b6d28008
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (63084851805 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (63084851805 : Int) * (193327485193028055183090480173147096394274519007649483076785956567210739613264516111746122164846596592213279378277642273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (12196035753235506680432625083629275316498857882085223301283897505747656030707235011174538936552773326578392746531707598937008352765 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanH0) = N3.frac (12196035753235506680432625083629275316498857882085223301283897505747656030707235011174538936552773326578392746531707598937008352765) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63084851805 : Int) * (3972839737300971565823000413702496469771410398498076412519855102255005160399564386005519606813083847108422370845955399883056640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) = N3.frac (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) / (13 : Rat)) = N3.frac (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((12196035753235506680432625083629275316498857882085223301283897505747656030707235011174538936552773326578392746531707598937008352765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanH0) - ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) / (13 : Rat))) = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((12196035753235506680432625083629275316498857882085223301283897505747656030707235011174538936552773326578392746531707598937008352765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (250626006072646921912462783958875681154065087215087145061381105745830121863316773877714020307825262829874103032163848885262142504249267578125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (47918333186865355862933041000276797707015926403288059368667065118818405305228635905217680224620898293748148008197941735436320379448631507115055667658089705 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanH0) + ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) / (13 : Rat))) = N3.frac (47918333186865355862933041000276797707015926403288059368667065118818405305228635905217680224620898293748148008197941735436320379448631507115055667658089705) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((126169703611 : Int) * 549755813888 - (63084851805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082F04AtanUp - q11EdgeS005G030082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((47918333186865355862933041000276797707015926403288059368667065118818405305228635905217680224620898293748148008197941735436320379448631507115055667658089705 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanH0) + ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F04AtanUp - q11EdgeS005G030082F04AtanDown)) = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082F04AtanSeries.lo = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abdbdcd45e6236a8
  have hBridge52 : q11EdgeS005G030082F04AtanSeries.hi = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb3ac7c2f60386a7
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanH0) - ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) / (13 : Rat))) = q11EdgeS005G030082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanH0) + ((q11EdgeS005G030082F04AtanDown * q11EdgeS005G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F04AtanUp - q11EdgeS005G030082F04AtanDown)) = q11EdgeS005G030082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8cdbf391c162ce0 : q11EdgeS005G030082F04AtanShifted.lo = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c27d059af93e7fc5 : q11EdgeS005G030082F04AtanShifted.hi = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanShifted_exact : atanS q11EdgeS005G030082F04AtanReduced = q11EdgeS005G030082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082F04AtanReduced q11EdgeS005G030082F04AtanRatio q11EdgeS005G030082F04AtanIndex q11EdgeS005G030082F04AtanSeries q11EdgeS005G030082F04AtanShifted
    q11EdgeS005G030082F04AtanIndex_exact q11EdgeS005G030082F04AtanRatio_exact q11EdgeS005G030082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04AtanSeries.lo = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abdbdcd45e6236a8
  have hBridge5 : q11EdgeS005G030082F04AtanSeries.hi = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb3ac7c2f60386a7
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G030082F04AtanSeries.lo) = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G030082F04AtanSeries.hi) = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G030082F04AtanShifted.lo = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8cdbf391c162ce0
  have hBridge17 : q11EdgeS005G030082F04AtanShifted.hi = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c27d059af93e7fc5
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G030082F04AtanSeries.lo) = q11EdgeS005G030082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G030082F04AtanSeries.hi) = q11EdgeS005G030082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G030082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5782fe23f5e1240 : q11EdgeS005G030082F04AtanPositive.lo = N3.frac (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f602cfd53782ff3d : q11EdgeS005G030082F04AtanPositive.hi = N3.frac (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F04AtanPositive_exact : atanP q11EdgeS005G030082F04AtanMagnitude = q11EdgeS005G030082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082F04AtanMagnitude q11EdgeS005G030082F04AtanReduced q11EdgeS005G030082F04AtanShifted q11EdgeS005G030082F04AtanPositive
    q11EdgeS005G030082F04AtanReduced_exact q11EdgeS005G030082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04AtanMagnitude = N3.frac (105040084658423411151461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12053420822325000000000 < (105040084658423411151461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082F04AtanShifted.lo = N3.frac (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8cdbf391c162ce0
  have hBridge24 : q11EdgeS005G030082F04AtanShifted.hi = N3.frac (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c27d059af93e7fc5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (47918333187246809756837619640854553911486502510716568492300809762618456100710202935315163792216165189398362298130923517425154367426944913322937451543782633 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F04AtanShifted.hi) = N3.frac (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (47918333186826759457997853374302278438286259548390333345235941698478952614943778066450729441443730334620742917722141123569367146720301137169401280451058455 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F04AtanShifted.lo) = N3.frac (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082F04AtanPositive.lo = N3.frac (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5782fe23f5e1240
  have hBridge46 : q11EdgeS005G030082F04AtanPositive.hi = N3.frac (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f602cfd53782ff3d
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F04AtanShifted.hi) = q11EdgeS005G030082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F04AtanShifted.lo) = q11EdgeS005G030082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082F04AtanValue_exact : atanI q11EdgeS005G030082F04AtanArgument = q11EdgeS005G030082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082F04AtanArgument q11EdgeS005G030082F04AtanMagnitude q11EdgeS005G030082F04AtanPositive q11EdgeS005G030082F04AtanValue
    q11EdgeS005G030082F04AtanMagnitude_exact q11EdgeS005G030082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04AtanArgument = N3.frac (105040084658423411151461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12053420822325000000000 ≤ (105040084658423411151461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G030082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F04AtanPositive.lo = N3.frac (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5782fe23f5e1240
  have hBridge10 : q11EdgeS005G030082F04AtanPositive.hi = N3.frac (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f602cfd53782ff3d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1601488577040 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1968252937316663043445440243553223321330662815009512068600856932649781295718134026449411968121353837255116008472040267422194561136635338273720296126131749133473697234944 rfl
  have hInt13 : (58259396911204294906844471740360800634707941243596861970568391882203673114404591418901725858913269840621990699474250798884416048800668845752208800449703873567921738639719 : Int) * 1099511627776 < ((1601488577040 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38030086888172082218800688742340657920964975467328230293127349359638181719431758911028046069210556090821514494600318510412601261646949603698714470926668250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS005G030082F04AtanPositive.lo) = N3.frac (1601488577040) 1099511627776 := root129_rdn_cert (1601488577040 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1601488577042 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6015379547341791702134882306601384921629646625115430763377410223186744134638871719121337620708976261998138552405031010048284005395176329880643830730503023354471207927807 rfl
  have hInt17 : (58259396911244354025204688951664021364612639883438119854397598122334720602855690876730394596906617538987968705108220070839232034101316949470478254864670475531507057006233 : Int) * 1099511627776 ≤ (1601488577042 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33982960278146953560111246679292496320665991657222311598350796069101218880511021218356120416622933666078491950667327767786511817388408612091790936322296976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS005G030082F04AtanPositive.hi) = N3.frac (1601488577042) 1099511627776 := root129_rup_cert (1601488577042 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G030082F04AtanValue.lo = N3.frac (100093036065) (68719476736) := by simp only [q11EdgeS005G030082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G030082F04AtanValue.hi = N3.frac (800744288521) (549755813888) := by simp only [q11EdgeS005G030082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1601488577040 : Int) * 68719476736 = (100093036065 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G030082F04AtanPositive.lo) = q11EdgeS005G030082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1601488577042 : Int) * 549755813888 = (800744288521 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G030082F04AtanPositive.hi) = q11EdgeS005G030082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G030082F04 : EV := ⟨⟨((3328146369031 : Rat) / 1099511627776), ((416018296131 : Rat) / 137438953472)⟩, ⟨((3315175496515 : Rat) / 2199023255552), ((1657587748261 : Rat) / 1099511627776)⟩, ⟨((100093036065 : Rat) / 68719476736), ((800744288521 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G030082F04AtU_exact : edge q11EdgeS005G030082F04U q11EdgeS005G030082Y = q11EdgeS005G030082F04 := by
  refine q11Edge082_exact q11EdgeS005G030082F04U q11EdgeS005G030082Y q11EdgeS005G030082F04LogArgument q11EdgeS005G030082F04AtanArgument q11EdgeS005G030082F04LogValue q11EdgeS005G030082F04AtanValue q11EdgeS005G030082F04
    q11EdgeS005G030082F04LogArgument_exact q11EdgeS005G030082F04AtanArgument_exact q11EdgeS005G030082F04LogValue_exact q11EdgeS005G030082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F04U = N3.frac (105040084658423411151461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (23413567211923171445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 23413567211923171445000 ≤ (105040084658423411151461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G030082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082F04LogValue.lo = N3.frac (3315175496515) (1099511627776) := by simp only [q11EdgeS005G030082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082F04LogValue.hi = N3.frac (1657587748261) (549755813888) := by simp only [q11EdgeS005G030082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3315175496515 : Int) * (2199023255552 : Int) = (3315175496515 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) = N3.frac (3315175496515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1657587748261 : Int) * (1099511627776 : Int) = (1657587748261 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) = N3.frac (1657587748261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082F04AtanValue.lo = N3.frac (100093036065) (68719476736) := by simp only [q11EdgeS005G030082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082F04AtanValue.hi = N3.frac (800744288521) (549755813888) := by simp only [q11EdgeS005G030082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3315175496515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1116152240963 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) - (1 : Rat)) = N3.frac (1116152240963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (105040084658423411151461 : Int) * (1116152240963 : Int) * (51486978794448856381888544112640000 : Int) = (117240725882442526751205919361496943 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) - (1 : Rat))) = N3.frac (117240725882442526751205919361496943) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5028025272895396131043803136 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (100093036065 : Int) * (5028025272895396131043803136 : Int) = (3770198390861244319222265625 : Int) * 4682713442384634289 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.lo) = N3.frac (3770198390861244319222265625) (5028025272895396131043803136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5028025272895396131043803136 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((117240725882442526751205919361496943 : Int) * 5028025272895396131043803136 + (3770198390861244319222265625 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (155847557404861668580041919361496943 : Int) * 51486978794448856381888544112640000 * 5028025272895396131043803136 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.lo)) = N3.frac (155847557404861668580041919361496943) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1657587748261 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (558076120485 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) - (1 : Rat)) = N3.frac (558076120485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5148697879444885638188854411264000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (105040084658423411151461 : Int) * (558076120485 : Int) * (5148697879444885638188854411264000 : Int) = (11724072588317780734381488323955717 : Int) * 23413567211923171445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) - (1 : Rat))) = N3.frac (11724072588317780734381488323955717) (5148697879444885638188854411264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (800744288521 : Int) * (40224202183163169048350425088 : Int) = (30161587126927621493847890625 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.hi) = N3.frac (30161587126927621493847890625) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5148697879444885638188854411264000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5148697879444885638188854411264000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11724072588317780734381488323955717 : Int) * 40224202183163169048350425088 + (30161587126927621493847890625 : Int) * 5148697879444885638188854411264000) * (5148697879444885638188854411264000 : Int) = (15584755740564516285594018323955717 : Int) * 5148697879444885638188854411264000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.hi)) = N3.frac (15584755740564516285594018323955717) (5148697879444885638188854411264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt79 : (3328146369031 : Int) * 51486978794448856381888544112640000 ≤ (155847557404861668580041919361496943 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (155847557404861668580041919361496943 : Int) * 1099511627776 < ((3328146369031 : Int)+1) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.lo))) = N3.frac (3328146369031) 1099511627776 := root129_rdn_cert (3328146369031 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5148697879444885638188854411264000 : Nat) := by decide +kernel
  have hInt83 : ((3328146369048 : Int)-1) * 5148697879444885638188854411264000 < (15584755740564516285594018323955717 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (15584755740564516285594018323955717 : Int) * 1099511627776 ≤ (3328146369048 : Int) * 5148697879444885638188854411264000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.hi))) = N3.frac (3328146369048) 1099511627776 := root129_rup_cert (3328146369048 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082F04.g.lo = N3.frac (3328146369031) (1099511627776) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3328146369031 : Int) * 1099511627776 = (3328146369031 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.lo))) = q11EdgeS005G030082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082F04.g.hi = N3.frac (416018296131) (137438953472) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3328146369048 : Int) * 137438953472 = (416018296131 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F04AtanValue.hi))) = q11EdgeS005G030082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082F04.l.lo = N3.frac (3315175496515) (2199023255552) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3315175496515 : Int) * 2199023255552 = (3315175496515 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.lo) = q11EdgeS005G030082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082F04.l.hi = N3.frac (1657587748261) (1099511627776) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1657587748261 : Int) * 1099511627776 = (1657587748261 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F04LogValue.hi) = q11EdgeS005G030082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082F04.a.lo = N3.frac (100093036065) (68719476736) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100093036065 : Int) * 68719476736 = (100093036065 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082F04AtanValue.lo = q11EdgeS005G030082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082F04.a.hi = N3.frac (800744288521) (549755813888) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (800744288521 : Int) * 549755813888 = (800744288521 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082F04AtanValue.hi = q11EdgeS005G030082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082F04_exact : edge (q11EdgeS005G030082X + frequencyEdge 4) q11EdgeS005G030082Y = q11EdgeS005G030082F04 := by
  rw [q11EdgeS005G030082F04U_exact]
  exact q11EdgeS005G030082F04AtU_exact

end Li2Lean.P0.Q11Data
end
