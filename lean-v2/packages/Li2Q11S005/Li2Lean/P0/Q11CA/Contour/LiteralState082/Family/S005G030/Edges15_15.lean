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

def q11EdgeS005G030082E2U : Rat := ((-47148102219077203241039 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082E2LogArgument : Rat := ((2368228496380610575779701320871508925933799521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082E2AtanArgument : Rat := ((-47148102219077203241039 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082E2U_exact : q11EdgeS005G030082X - 2 = q11EdgeS005G030082E2U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 1 - (2 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (-47148102219077203241039 : Int) * 23413567211923171445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - (2 : Rat)) = N3.frac (-47148102219077203241039) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082E2U = N3.frac (-47148102219077203241039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-47148102219077203241039 : Int) * 23413567211923171445000 = (-47148102219077203241039 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - (2 : Rat)) = q11EdgeS005G030082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082E2LogArgument_exact : q11EdgeS005G030082E2U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082E2LogArgument := by
  have hBridge1 : q11EdgeS005G030082E2U = N3.frac (-47148102219077203241039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47148102219077203241039 : Int) * (-47148102219077203241039 : Int) * (548195129587243791871419225306863388025000000 : Int) = (2222943542860552696561295695871508925933799521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2U * q11EdgeS005G030082E2U) = N3.frac (2222943542860552696561295695871508925933799521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2U ^ 2) = (q11EdgeS005G030082E2U * q11EdgeS005G030082E2U) := pow_two q11EdgeS005G030082E2U
  have hBridge8 : (q11EdgeS005G030082E2U ^ 2) = N3.frac (2222943542860552696561295695871508925933799521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2222943542860552696561295695871508925933799521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (2368228496380610575779701320871508925933799521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082E2U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (2368228496380610575779701320871508925933799521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082E2LogArgument = N3.frac (2368228496380610575779701320871508925933799521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2368228496380610575779701320871508925933799521 : Int) * 548195129587243791871419225306863388025000000 = (2368228496380610575779701320871508925933799521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082E2U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082E2AtanArgument_exact : q11EdgeS005G030082E2U / q11EdgeS005G030082Y = q11EdgeS005G030082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G030082E2U = N3.frac (-47148102219077203241039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47148102219077203241039 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (-47148102219077203241039 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2U / q11EdgeS005G030082Y) = N3.frac (-47148102219077203241039) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082E2AtanArgument = N3.frac (-47148102219077203241039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-47148102219077203241039 : Int) * 12053420822325000000000 = (-47148102219077203241039 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082E2U / q11EdgeS005G030082Y) = q11EdgeS005G030082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082E2LogK : Int := 2
def q11EdgeS005G030082E2LogDown : Rat := ((593742681315 : Rat) / 549755813888)
def q11EdgeS005G030082E2LogUp : Rat := ((1187485362631 : Rat) / 1099511627776)
def q11EdgeS005G030082E2LogY : Rat := ((43986867427 : Rat) / 1143498495203)
theorem q11EdgeS005G030082E2LogK_exact : logRed q11EdgeS005G030082E2LogArgument = q11EdgeS005G030082E2LogK := by
  have hBridge1 : q11EdgeS005G030082E2LogArgument = N3.frac (2368228496380610575779701320871508925933799521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (214106961532046459720261138396048810033982881 : Int) * 2368228496380610575779701320871508925933799521 + (-924952047559122454925608828954732886116046920 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082E2LogArgument.num = (2368228496380610575779701320871508925933799521 : Int) ∧ q11EdgeS005G030082E2LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (214106961532046459720261138396048810033982881) (-924952047559122454925608828954732886116046920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2368228496380610575779701320871508925933799521 := by decide +kernel
  have hInt6 : (2368228496380610575779701320871508925933799521 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2368228496380610575779701320871508925933799521 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2192780518348975167485676901227453552100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2368228496380610575779701320871508925933799521 : Int) * 1 * (2192780518348975167485676901227453552100000000 : Int) = (2368228496380610575779701320871508925933799521 : Int) * 548195129587243791871419225306863388025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082E2LogArgument / pow2z (2 : Int)) = N3.frac (2368228496380610575779701320871508925933799521) (2192780518348975167485676901227453552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2192780518348975167485676901227453552100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2368228496380610575779701320871508925933799521 : Int) * 3 ≤ (4 : Int) * 2192780518348975167485676901227453552100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2192780518348975167485676901227453552100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2192780518348975167485676901227453552100000000 ≤ (2368228496380610575779701320871508925933799521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 148 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2368228496380610575779701320871508925933799521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G030082E2LogDown_exact : rdn (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK) = q11EdgeS005G030082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G030082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G030082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogArgument = N3.frac (2368228496380610575779701320871508925933799521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2192780518348975167485676901227453552100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2368228496380610575779701320871508925933799521 : Int) * 1 * (2192780518348975167485676901227453552100000000 : Int) = (2368228496380610575779701320871508925933799521 : Int) * 548195129587243791871419225306863388025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK) = N3.frac (2368228496380610575779701320871508925933799521) (2192780518348975167485676901227453552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2192780518348975167485676901227453552100000000 : Nat) := by decide +kernel
  have hInt17 : (1187485362630 : Int) * 2192780518348975167485676901227453552100000000 ≤ (2368228496380610575779701320871508925933799521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2368228496380610575779701320871508925933799521 : Int) * 1099511627776 < ((1187485362630 : Int)+1) * 2192780518348975167485676901227453552100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK)) = N3.frac (1187485362630) 1099511627776 := root129_rdn_cert (1187485362630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082E2LogDown = N3.frac (593742681315) (549755813888) := by simp only [q11EdgeS005G030082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1187485362630 : Int) * 549755813888 = (593742681315 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK)) = q11EdgeS005G030082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082E2LogUp_exact : rup (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK) = q11EdgeS005G030082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G030082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G030082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogArgument = N3.frac (2368228496380610575779701320871508925933799521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2192780518348975167485676901227453552100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2368228496380610575779701320871508925933799521 : Int) * 1 * (2192780518348975167485676901227453552100000000 : Int) = (2368228496380610575779701320871508925933799521 : Int) * 548195129587243791871419225306863388025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK) = N3.frac (2368228496380610575779701320871508925933799521) (2192780518348975167485676901227453552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2192780518348975167485676901227453552100000000 : Nat) := by decide +kernel
  have hInt17 : ((1187485362631 : Int)-1) * 2192780518348975167485676901227453552100000000 < (2368228496380610575779701320871508925933799521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2368228496380610575779701320871508925933799521 : Int) * 1099511627776 ≤ (1187485362631 : Int) * 2192780518348975167485676901227453552100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK)) = N3.frac (1187485362631) 1099511627776 := root129_rup_cert (1187485362631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082E2LogUp = N3.frac (1187485362631) (1099511627776) := by simp only [q11EdgeS005G030082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1187485362631 : Int) * 1099511627776 = (1187485362631 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082E2LogArgument / pow2z q11EdgeS005G030082E2LogK)) = q11EdgeS005G030082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082E2LogY_exact : logCoordinate q11EdgeS005G030082E2LogDown = q11EdgeS005G030082E2LogY := by
  have hBridge1 : q11EdgeS005G030082E2LogDown = N3.frac (593742681315) (549755813888) := by simp only [q11EdgeS005G030082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((593742681315 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (43986867427 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082E2LogDown - (1 : Rat)) = N3.frac (43986867427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((593742681315 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1143498495203 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082E2LogDown + (1 : Rat)) = N3.frac (1143498495203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43986867427 : Int) * 549755813888 * (1143498495203 : Int) = (43986867427 : Int) * 549755813888 * (1143498495203 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082E2LogDown - (1 : Rat)) / (q11EdgeS005G030082E2LogDown + (1 : Rat))) = N3.frac (43986867427) (1143498495203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082E2LogDown = ((q11EdgeS005G030082E2LogDown - (1 : Rat)) / (q11EdgeS005G030082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082E2LogDown = N3.frac (43986867427) (1143498495203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43986867427 : Int) * 1143498495203 = (43986867427 : Int) * 1143498495203 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082E2LogDown = q11EdgeS005G030082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082E2LogH0 : Rat := ((13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812 : Rat) / 13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785)
def q11EdgeS005G030082E2LogH1 : Rat := ((3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763 : Rat) / 10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865)
def q11EdgeS005G030082E2LogH2 : Rat := ((1550979739529145705352608930627644295841391130651912977400073276012654176352 : Rat) / 7746701530326933160709477383311462964155415987200339318079284595629422069985)
def q11EdgeS005G030082E2LogH3 : Rat := ((169464105114478806433955232301024888795253198503199 : Rat) / 1184883425092447700932457710236809074982706105684933)
def q11EdgeS005G030082E2LogH4 : Rat := ((14400890494401143816526260 : Rat) / 129451292044621015987109691)
def q11EdgeS005G030082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082E2LogP1 : Rat := ((1934844506040473600329 : Rat) / 1307588808531525414011209)
def q11EdgeS005G030082E2LogP2 : Rat := ((3743623262555004282470848997271591628908241 : Rat) / 1709788492196894229339765815637531132731177641681)
def q11EdgeS005G030082E2LogP3 : Rat := ((7243328902239863470456192562234156615977581688028080228848411289 : Rat) / 2235700297352650262831018003841692053147306201212219139416820951119602329)
def q11EdgeS005G030082E2LogP4 : Rat := ((14014715131942974529043008039711591851034703462434804781379768972661585688437597714081 : Rat) / 2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761)
def q11EdgeS005G030082E2LogP5 : Rat := ((27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649 : Rat) / 3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049)
def q11EdgeS005G030082E2LogP6 : Rat := ((52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521 : Rat) / 4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241)
theorem q11EdgeS005G030082E2LogH6_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 6 0 = q11EdgeS005G030082E2LogH6 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082E2LogH5_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 5 1 = q11EdgeS005G030082E2LogH5 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1934844506040473600329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1307588808531525414011209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH6)) = q11EdgeS005G030082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 5 0 q11EdgeS005G030082E2LogH6 q11EdgeS005G030082E2LogH5 q11EdgeS005G030082E2LogH6_exact hBridge32
theorem q11EdgeS005G030082E2LogH4_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 4 2 = q11EdgeS005G030082E2LogH4 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH4 = N3.frac (14400890494401143816526260) (129451292044621015987109691) := by simp only [q11EdgeS005G030082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14383476893846779554123299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1934844506040473600329 : Int) * (1 : Int) * (14383476893846779554123299 : Int) = (1934844506040473600329 : Int) * 1307588808531525414011209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH5) = N3.frac (1934844506040473600329) (14383476893846779554123299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14383476893846779554123299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (129451292044621015987109691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14383476893846779554123299 + (1934844506040473600329 : Int) * 9) * (129451292044621015987109691 : Int) = (14400890494401143816526260 : Int) * 9 * 14383476893846779554123299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH5)) = N3.frac (14400890494401143816526260) (129451292044621015987109691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129451292044621015987109691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129451292044621015987109691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14400890494401143816526260 : Int) * 129451292044621015987109691 = (14400890494401143816526260 : Int) * 129451292044621015987109691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH5)) = q11EdgeS005G030082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 4 1 q11EdgeS005G030082E2LogH5 q11EdgeS005G030082E2LogH4 q11EdgeS005G030082E2LogH5_exact hBridge32
theorem q11EdgeS005G030082E2LogH3_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 3 3 = q11EdgeS005G030082E2LogH3 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH3 = N3.frac (169464105114478806433955232301024888795253198503199) (1184883425092447700932457710236809074982706105684933) := by simp only [q11EdgeS005G030082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E2LogH4 = N3.frac (14400890494401143816526260) (129451292044621015987109691) := by simp only [q11EdgeS005G030082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129451292044621015987109691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (169269060727492528704636815748115582140386586526419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1934844506040473600329 : Int) * (14400890494401143816526260 : Int) * (169269060727492528704636815748115582140386586526419 : Int) = (27863483855182532759773793272758093552373139540 : Int) * 1307588808531525414011209 * 129451292044621015987109691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH4) = N3.frac (27863483855182532759773793272758093552373139540) (169269060727492528704636815748115582140386586526419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (169269060727492528704636815748115582140386586526419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1184883425092447700932457710236809074982706105684933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 169269060727492528704636815748115582140386586526419 + (27863483855182532759773793272758093552373139540 : Int) * 7) * (1184883425092447700932457710236809074982706105684933 : Int) = (169464105114478806433955232301024888795253198503199 : Int) * 7 * 169269060727492528704636815748115582140386586526419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH4)) = N3.frac (169464105114478806433955232301024888795253198503199) (1184883425092447700932457710236809074982706105684933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1184883425092447700932457710236809074982706105684933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1184883425092447700932457710236809074982706105684933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (169464105114478806433955232301024888795253198503199 : Int) * 1184883425092447700932457710236809074982706105684933 = (169464105114478806433955232301024888795253198503199 : Int) * 1184883425092447700932457710236809074982706105684933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH4)) = q11EdgeS005G030082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 3 2 q11EdgeS005G030082E2LogH4 q11EdgeS005G030082E2LogH3 q11EdgeS005G030082E2LogH4_exact hBridge32
theorem q11EdgeS005G030082E2LogH2_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 2 4 = q11EdgeS005G030082E2LogH2 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH2 = N3.frac (1550979739529145705352608930627644295841391130651912977400073276012654176352) (7746701530326933160709477383311462964155415987200339318079284595629422069985) := by simp only [q11EdgeS005G030082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E2LogH3 = N3.frac (169464105114478806433955232301024888795253198503199) (1184883425092447700932457710236809074982706105684933) := by simp only [q11EdgeS005G030082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1184883425092447700932457710236809074982706105684933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1549340306065386632141895476662292592831083197440067863615856919125884413997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1934844506040473600329 : Int) * (169464105114478806433955232301024888795253198503199 : Int) * (1549340306065386632141895476662292592831083197440067863615856919125884413997 : Int) = (327886692751814642142690793070340602061586642369022756843271377353952471 : Int) * 1307588808531525414011209 * 1184883425092447700932457710236809074982706105684933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH3) = N3.frac (327886692751814642142690793070340602061586642369022756843271377353952471) (1549340306065386632141895476662292592831083197440067863615856919125884413997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1549340306065386632141895476662292592831083197440067863615856919125884413997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7746701530326933160709477383311462964155415987200339318079284595629422069985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1549340306065386632141895476662292592831083197440067863615856919125884413997 + (327886692751814642142690793070340602061586642369022756843271377353952471 : Int) * 5) * (7746701530326933160709477383311462964155415987200339318079284595629422069985 : Int) = (1550979739529145705352608930627644295841391130651912977400073276012654176352 : Int) * 5 * 1549340306065386632141895476662292592831083197440067863615856919125884413997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH3)) = N3.frac (1550979739529145705352608930627644295841391130651912977400073276012654176352) (7746701530326933160709477383311462964155415987200339318079284595629422069985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7746701530326933160709477383311462964155415987200339318079284595629422069985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7746701530326933160709477383311462964155415987200339318079284595629422069985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1550979739529145705352608930627644295841391130651912977400073276012654176352 : Int) * 7746701530326933160709477383311462964155415987200339318079284595629422069985 = (1550979739529145705352608930627644295841391130651912977400073276012654176352 : Int) * 7746701530326933160709477383311462964155415987200339318079284595629422069985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH3)) = q11EdgeS005G030082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 2 3 q11EdgeS005G030082E2LogH3 q11EdgeS005G030082E2LogH2 q11EdgeS005G030082E2LogH3_exact hBridge32
theorem q11EdgeS005G030082E2LogH1_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 1 5 = q11EdgeS005G030082E2LogH1 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH1 = N3.frac (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763) (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865) := by simp only [q11EdgeS005G030082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E2LogH2 = N3.frac (1550979739529145705352608930627644295841391130651912977400073276012654176352) (7746701530326933160709477383311462964155415987200339318079284595629422069985) := by simp only [q11EdgeS005G030082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7746701530326933160709477383311462964155415987200339318079284595629422069985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1934844506040473600329 : Int) * (1550979739529145705352608930627644295841391130651912977400073276012654176352 : Int) * (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) = (3000904628008052328971069348116680987406613638887643124110004889157084494901272189992163531219808 : Int) * 1307588808531525414011209 * 7746701530326933160709477383311462964155415987200339318079284595629422069985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH2) = N3.frac (3000904628008052328971069348116680987406613638887643124110004889157084494901272189992163531219808) (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 + (3000904628008052328971069348116680987406613638887643124110004889157084494901272189992163531219808 : Int) * 3) * (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) = (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763 : Int) * 3 * 10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH2)) = N3.frac (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763) (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763 : Int) * 10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 = (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763 : Int) * 10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH2)) = q11EdgeS005G030082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 1 4 q11EdgeS005G030082E2LogH2 q11EdgeS005G030082E2LogH1 q11EdgeS005G030082E2LogH2_exact hBridge32
theorem q11EdgeS005G030082E2LogH0_exact : hsum (q11EdgeS005G030082E2LogY ^ 2) 0 6 = q11EdgeS005G030082E2LogH0 := by
  have hBridge1 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge8 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E2LogH0 = N3.frac (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812) (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785) := by simp only [q11EdgeS005G030082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E2LogH1 = N3.frac (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763) (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865) := by simp only [q11EdgeS005G030082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1934844506040473600329 : Int) * (3379500979324521092340993551680471028895000511107336902266417241114135766879128133937300260455373763 : Int) * (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) = (6538808903004449798545734811131126313743140580521182442834045426275246813179786193719527305159406855404034479223974768027 : Int) * 1307588808531525414011209 * 10129500224089539120036067446997063043722781692405347777426921708674936047152680585241924290772461865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH1) = N3.frac (6538808903004449798545734811131126313743140580521182442834045426275246813179786193719527305159406855404034479223974768027) (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 + (6538808903004449798545734811131126313743140580521182442834045426275246813179786193719527305159406855404034479223974768027 : Int) * 1) * (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) = (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812 : Int) * 1 * 13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH1)) = N3.frac (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812) (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812 : Int) * 13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 = (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812 : Int) * 13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082E2LogY ^ 2) * q11EdgeS005G030082E2LogH1)) = q11EdgeS005G030082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 0 5 q11EdgeS005G030082E2LogH1 q11EdgeS005G030082E2LogH0 q11EdgeS005G030082E2LogH1_exact hBridge32
theorem q11EdgeS005G030082E2LogP0_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082E2LogP0 := by
  have hBridge1 : q11EdgeS005G030082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082E2LogP1_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082E2LogP1 := by
  have hBridge1 : q11EdgeS005G030082E2LogP1 = N3.frac (1934844506040473600329) (1307588808531525414011209) := by simp only [q11EdgeS005G030082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge10 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1934844506040473600329 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1 * 1307588808531525414011209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogP0 * (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1934844506040473600329 : Int) * 1307588808531525414011209 = (1934844506040473600329 : Int) * 1307588808531525414011209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E2LogP0 * (q11EdgeS005G030082E2LogY ^ 2)) = q11EdgeS005G030082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 0 q11EdgeS005G030082E2LogP0 q11EdgeS005G030082E2LogP1 q11EdgeS005G030082E2LogP0_exact hBridge19
theorem q11EdgeS005G030082E2LogP2_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082E2LogP2 := by
  have hBridge1 : q11EdgeS005G030082E2LogP2 = N3.frac (3743623262555004282470848997271591628908241) (1709788492196894229339765815637531132731177641681) := by simp only [q11EdgeS005G030082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E2LogP1 = N3.frac (1934844506040473600329) (1307588808531525414011209) := by simp only [q11EdgeS005G030082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge10 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge9.trans hBridge8
  have hInt11 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1709788492196894229339765815637531132731177641681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1934844506040473600329 : Int) * (1934844506040473600329 : Int) * (1709788492196894229339765815637531132731177641681 : Int) = (3743623262555004282470848997271591628908241 : Int) * 1307588808531525414011209 * 1307588808531525414011209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogP1 * (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (3743623262555004282470848997271591628908241) (1709788492196894229339765815637531132731177641681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1709788492196894229339765815637531132731177641681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1709788492196894229339765815637531132731177641681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3743623262555004282470848997271591628908241 : Int) * 1709788492196894229339765815637531132731177641681 = (3743623262555004282470848997271591628908241 : Int) * 1709788492196894229339765815637531132731177641681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E2LogP1 * (q11EdgeS005G030082E2LogY ^ 2)) = q11EdgeS005G030082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 1 q11EdgeS005G030082E2LogP1 q11EdgeS005G030082E2LogP2 q11EdgeS005G030082E2LogP1_exact hBridge19
theorem q11EdgeS005G030082E2LogP3_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082E2LogP3 := by
  have hBridge1 : q11EdgeS005G030082E2LogP3 = N3.frac (7243328902239863470456192562234156615977581688028080228848411289) (2235700297352650262831018003841692053147306201212219139416820951119602329) := by simp only [q11EdgeS005G030082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E2LogP2 = N3.frac (3743623262555004282470848997271591628908241) (1709788492196894229339765815637531132731177641681) := by simp only [q11EdgeS005G030082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge10 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge9.trans hBridge8
  have hInt11 : (1709788492196894229339765815637531132731177641681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2235700297352650262831018003841692053147306201212219139416820951119602329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3743623262555004282470848997271591628908241 : Int) * (1934844506040473600329 : Int) * (2235700297352650262831018003841692053147306201212219139416820951119602329 : Int) = (7243328902239863470456192562234156615977581688028080228848411289 : Int) * 1709788492196894229339765815637531132731177641681 * 1307588808531525414011209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogP2 * (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (7243328902239863470456192562234156615977581688028080228848411289) (2235700297352650262831018003841692053147306201212219139416820951119602329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2235700297352650262831018003841692053147306201212219139416820951119602329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2235700297352650262831018003841692053147306201212219139416820951119602329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7243328902239863470456192562234156615977581688028080228848411289 : Int) * 2235700297352650262831018003841692053147306201212219139416820951119602329 = (7243328902239863470456192562234156615977581688028080228848411289 : Int) * 2235700297352650262831018003841692053147306201212219139416820951119602329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E2LogP2 * (q11EdgeS005G030082E2LogY ^ 2)) = q11EdgeS005G030082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 2 q11EdgeS005G030082E2LogP2 q11EdgeS005G030082E2LogP3 q11EdgeS005G030082E2LogP2_exact hBridge19
theorem q11EdgeS005G030082E2LogP4_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082E2LogP4 := by
  have hBridge1 : q11EdgeS005G030082E2LogP4 = N3.frac (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081) (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761) := by simp only [q11EdgeS005G030082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E2LogP3 = N3.frac (7243328902239863470456192562234156615977581688028080228848411289) (2235700297352650262831018003841692053147306201212219139416820951119602329) := by simp only [q11EdgeS005G030082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge10 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge9.trans hBridge8
  have hInt11 : (2235700297352650262831018003841692053147306201212219139416820951119602329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7243328902239863470456192562234156615977581688028080228848411289 : Int) * (1934844506040473600329 : Int) * (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 : Int) = (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081 : Int) * 2235700297352650262831018003841692053147306201212219139416820951119602329 * 1307588808531525414011209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogP3 * (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081) (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081 : Int) * 2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 = (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081 : Int) * 2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E2LogP3 * (q11EdgeS005G030082E2LogY ^ 2)) = q11EdgeS005G030082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 3 q11EdgeS005G030082E2LogP3 q11EdgeS005G030082E2LogP4 q11EdgeS005G030082E2LogP3_exact hBridge19
theorem q11EdgeS005G030082E2LogP5_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082E2LogP5 := by
  have hBridge1 : q11EdgeS005G030082E2LogP5 = N3.frac (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649) (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049) := by simp only [q11EdgeS005G030082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E2LogP4 = N3.frac (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081) (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761) := by simp only [q11EdgeS005G030082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge10 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge9.trans hBridge8
  have hInt11 : (2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14014715131942974529043008039711591851034703462434804781379768972661585688437597714081 : Int) * (1934844506040473600329 : Int) * (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 : Int) = (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649 : Int) * 2923376688048929038971448036651389045807440603868787237352646957770544313752577369478188828505761 * 1307588808531525414011209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogP4 * (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649) (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649 : Int) * 3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 = (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649 : Int) * 3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E2LogP4 * (q11EdgeS005G030082E2LogY ^ 2)) = q11EdgeS005G030082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 4 q11EdgeS005G030082E2LogP4 q11EdgeS005G030082E2LogP5 q11EdgeS005G030082E2LogP4_exact hBridge19
theorem q11EdgeS005G030082E2LogP6_exact : (q11EdgeS005G030082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082E2LogP6 := by
  have hBridge1 : q11EdgeS005G030082E2LogP6 = N3.frac (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521) (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241) := by simp only [q11EdgeS005G030082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E2LogP5 = N3.frac (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649) (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049) := by simp only [q11EdgeS005G030082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge10 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge9.trans hBridge8
  have hInt11 : (3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27116294576762155351791849995657717027740087138638311307482795850244236257087573607452991335322598409532649 : Int) * (1934844506040473600329 : Int) * (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 : Int) = (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521 : Int) * 3822574640414735972171185273271191611410056354034277943161783450896559551099225552606095123356542367899068635488775075049 * 1307588808531525414011209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E2LogP5 * (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521) (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521 : Int) * 4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 = (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521 : Int) * 4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E2LogP5 * (q11EdgeS005G030082E2LogY ^ 2)) = q11EdgeS005G030082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2LogY ^ 2) 5 q11EdgeS005G030082E2LogP5 q11EdgeS005G030082E2LogP6 q11EdgeS005G030082E2LogP5_exact hBridge19
def q11EdgeS005G030082E2LogPositive : QI := ⟨((1608878185263 : Rat) / 1099511627776), ((1608878185265 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082E2LogPositive_exact : logPos q11EdgeS005G030082E2LogArgument q11EdgeS005G030082E2LogK = q11EdgeS005G030082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082E2LogArgument q11EdgeS005G030082E2LogK q11EdgeS005G030082E2LogDown q11EdgeS005G030082E2LogUp q11EdgeS005G030082E2LogY q11EdgeS005G030082E2LogH0 q11EdgeS005G030082E2LogP6 q11EdgeS005G030082E2LogPositive
    q11EdgeS005G030082E2LogDown_exact q11EdgeS005G030082E2LogUp_exact q11EdgeS005G030082E2LogY_exact q11EdgeS005G030082E2LogH0_exact q11EdgeS005G030082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E2LogDown = N3.frac (593742681315) (549755813888) := by simp only [q11EdgeS005G030082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082E2LogUp = N3.frac (1187485362631) (1099511627776) := by simp only [q11EdgeS005G030082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082E2LogY = N3.frac (43986867427) (1143498495203) := by simp only [q11EdgeS005G030082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082E2LogH0 = N3.frac (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812) (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785) := by simp only [q11EdgeS005G030082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082E2LogP6 = N3.frac (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521) (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241) := by simp only [q11EdgeS005G030082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (593742681315 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1143498495203 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1143498495203 ≤ (43986867427 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43986867427 : Int) * (13251759937940064593371702706695810059849588407309294255498413702782854091371996325973839129735578711625676856447829609812812 : Int) * (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) = (582903407564599368740457749892685662318976780832830004201541389353109583885864546930942338469903954353402111533712791188721299730074724 : Int) * 1143498495203 * 13245221129037060143573156971884678933535845266728773073055579657356578844558816539780119602430419304770272821968605635044785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0) = N3.frac (582903407564599368740457749892685662318976780832830004201541389353109583885864546930942338469903954353402111533712791188721299730074724) (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (582903407564599368740457749892685662318976780832830004201541389353109583885864546930942338469903954353402111533712791188721299730074724 : Int) * (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) = (1165806815129198737480915499785371324637953561665660008403082778706219167771729093861884676939807908706804223067425582377442599460149448 : Int) * 1 * 15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) = N3.frac (1165806815129198737480915499785371324637953561665660008403082778706219167771729093861884676939807908706804223067425582377442599460149448) (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5715612358182008146538023253372804761169097322999322103757847593262618548450906249013484058832098467392897404127997555732969340535095257147443769181768815923 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43986867427 : Int) * (52465813586023345620236259906275489378349328020620927047341644465511199386478180310556234286154954377289930813585589499302641521 : Int) * (5715612358182008146538023253372804761169097322999322103757847593262618548450906249013484058832098467392897404127997555732969340535095257147443769181768815923 : Int) = (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * 1143498495203 * 4998355819582728803821232231877222206661514858440661600953303649314464473903894347330114768820998902427269593332750147857799376045494475102224241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) = N3.frac (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467) (5715612358182008146538023253372804761169097322999322103757847593262618548450906249013484058832098467392897404127997555732969340535095257147443769181768815923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1143498495203 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (43986867427 : Int) * (43986867427 : Int) * (1307588808531525414011209 : Int) = (1934844506040473600329 : Int) * 1143498495203 * 1143498495203 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) = N3.frac (1934844506040473600329) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082E2LogY ^ 2) = (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogY) := pow_two q11EdgeS005G030082E2LogY
  have hBridge38 : (q11EdgeS005G030082E2LogY ^ 2) = N3.frac (1934844506040473600329) (1307588808531525414011209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1307588808531525414011209 - (1934844506040473600329 : Int) * 1) * (1307588808531525414011209 : Int) = (1305653964025484940410880 : Int) * 1 * 1307588808531525414011209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2)) = N3.frac (1305653964025484940410880) (1307588808531525414011209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5715612358182008146538023253372804761169097322999322103757847593262618548450906249013484058832098467392897404127997555732969340535095257147443769181768815923 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1307588808531525414011209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5707154943207414571533394244340995646788968410148137062092720327117677685609161393019583185327047309563741705118492949492070702695016384339534728513569423360 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1305653964025484940410880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * 1307588808531525414011209 * (5707154943207414571533394244340995646788968410148137062092720327117677685609161393019583185327047309563741705118492949492070702695016384339534728513569423360 : Int) = (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * 5715612358182008146538023253372804761169097322999322103757847593262618548450906249013484058832098467392897404127997555732969340535095257147443769181768815923 * (1305653964025484940410880 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))) = N3.frac (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467) (5707154943207414571533394244340995646788968410148137062092720327117677685609161393019583185327047309563741705118492949492070702695016384339534728513569423360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5707154943207414571533394244340995646788968410148137062092720327117677685609161393019583185327047309563741705118492949492070702695016384339534728513569423360 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * (2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 : Int) = (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * 1 * 5707154943207414571533394244340995646788968410148137062092720327117677685609161393019583185327047309563741705118492949492070702695016384339534728513569423360 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2)))) = N3.frac (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467) (2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G030082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G030082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G030082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G030082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1187485362631 : Int) * 549755813888 - (593742681315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082E2LogUp - q11EdgeS005G030082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1187485362630 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (593742681315 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1187485362630 : Int) = (1 : Int) * 1099511627776 * (593742681315 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082E2LogUp - q11EdgeS005G030082E2LogDown) / q11EdgeS005G030082E2LogDown) = N3.frac (1) (1187485362630) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1165806815129198737480915499785371324637953561665660008403082778706219167771729093861884676939807908706804223067425582377442599460149448 : Int) * 2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 - (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * 15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355) * (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 : Int) = (2416095697557720642788598557740015931973179151697028051024756336457390862828410589451743536461921460774958670260099819721754687976680589912546063017508181711 : Int) * 15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 * 2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) = N3.frac (2416095697557720642788598557740015931973179151697028051024756336457390862828410589451743536461921460774958670260099819721754687976680589912546063017508181711) (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2416095697557720642788598557740015931973179151697028051024756336457390862828410589451743536461921460774958670260099819721754687976680589912546063017508181711 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480) * (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 : Int) = (4380319369744342509064301393345794587691416410639097886509643471991216155459326149976728303030208362747589374155374371274989805891019341855369046654983122709859497881954207 : Int) * 31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogK : Rat) * L2.lo)) = N3.frac (4380319369744342509064301393345794587691416410639097886509643471991216155459326149976728303030208362747589374155374371274989805891019341855369046654983122709859497881954207) (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (697541159725350669854081518752788356829762805684772307589110262203271717130008614702393500428861337835568430625593582715697530329390891419276466818325151744 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1165806815129198737480915499785371324637953561665660008403082778706219167771729093861884676939807908706804223067425582377442599460149448 : Int) * 2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 + (2307806786658104363924333452915655396624998535737589040253255467880609401196779453748638766173449959773085526239191575823468601535132636467 : Int) * 15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355) * (697541159725350669854081518752788356829762805684772307589110262203271717130008614702393500428861337835568430625593582715697530329390891419276466818325151744 : Int) = (53691015501282682079118841427073598629078113685365483928327202726318883297778464062781119173134876516555811690577754105103028116419894622863451039787248533 : Int) * 15145890429684858962594912128894238539349033914565002171381521323370146257545231157665114153874547096517128411528868863781857849012666355 * 2853577471603707285766697122170497823394484205074068531046360163558838842804580696509791592663523654781870852559246474746035351347508192169767364256784711680 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) = N3.frac (53691015501282682079118841427073598629078113685365483928327202726318883297778464062781119173134876516555811690577754105103028116419894622863451039787248533) (697541159725350669854081518752788356829762805684772307589110262203271717130008614702393500428861337835568430625593582715697530329390891419276466818325151744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (697541159725350669854081518752788356829762805684772307589110262203271717130008614702393500428861337835568430625593582715697530329390891419276466818325151744 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1187485362630 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((53691015501282682079118841427073598629078113685365483928327202726318883297778464062781119173134876516555811690577754105103028116419894622863451039787248533 : Int) * 1187485362630 + (1 : Int) * 697541159725350669854081518752788356829762805684772307589110262203271717130008614702393500428861337835568430625593582715697530329390891419276466818325151744) * (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 : Int) = (2416095697584154158069014117152698786771588432888030409960146971656439702420643522796256317762673510805036066100421668761422493507518804274800310787931007281 : Int) * 697541159725350669854081518752788356829762805684772307589110262203271717130008614702393500428861337835568430625593582715697530329390891419276466818325151744 * 1187485362630 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogUp - q11EdgeS005G030082E2LogDown) / q11EdgeS005G030082E2LogDown)) = N3.frac (2416095697584154158069014117152698786771588432888030409960146971656439702420643522796256317762673510805036066100421668761422493507518804274800310787931007281) (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2416095697584154158069014117152698786771588432888030409960146971656439702420643522796256317762673510805036066100421668761422493507518804274800310787931007281 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480) * (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 : Int) = (4380319369746863405531814884383922907916681591024568592595808832223634058145946181041983204519700094901795918161618970564394576197333966337206035628607161959063645412857953 : Int) * 31389352187640780143433668343875476057339326255814753841509961799147227270850387661607707519298760202600579378151711222206388864822590113867441006824631828480 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogUp - q11EdgeS005G030082E2LogDown) / q11EdgeS005G030082E2LogDown)) + ((q11EdgeS005G030082E2LogK : Rat) * L2.hi)) = N3.frac (4380319369746863405531814884383922907916681591024568592595808832223634058145946181041983204519700094901795918161618970564394576197333966337206035628607161959063645412857953) (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1608878185263 : Int) * 2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 ≤ (4380319369744342509064301393345794587691416410639097886509643471991216155459326149976728303030208362747589374155374371274989805891019341855369046654983122709859497881954207 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (4380319369744342509064301393345794587691416410639097886509643471991216155459326149976728303030208362747589374155374371274989805891019341855369046654983122709859497881954207 : Int) * 1099511627776 < ((1608878185263 : Int)+1) * 2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogK : Rat) * L2.lo))) = N3.frac (1608878185263) 1099511627776 := root129_rdn_cert (1608878185263 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1608878185265 : Int)-1) * 2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 < (4380319369746863405531814884383922907916681591024568592595808832223634058145946181041983204519700094901795918161618970564394576197333966337206035628607161959063645412857953 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (4380319369746863405531814884383922907916681591024568592595808832223634058145946181041983204519700094901795918161618970564394576197333966337206035628607161959063645412857953 : Int) * 1099511627776 ≤ (1608878185265 : Int) * 2993521898998334898322455248248622518285687089520907768393512897410128333172835127030153991632343311557825029196902391644133459551104556452507115061248000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogUp - q11EdgeS005G030082E2LogDown) / q11EdgeS005G030082E2LogDown)) + ((q11EdgeS005G030082E2LogK : Rat) * L2.hi))) = N3.frac (1608878185265) 1099511627776 := root129_rup_cert (1608878185265 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082E2LogPositive.lo = N3.frac (1608878185263) (1099511627776) := by simp only [q11EdgeS005G030082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082E2LogPositive.hi = N3.frac (1608878185265) (1099511627776) := by simp only [q11EdgeS005G030082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1608878185263 : Int) * 1099511627776 = (1608878185263 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogK : Rat) * L2.lo))) = q11EdgeS005G030082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1608878185265 : Int) * 1099511627776 = (1608878185265 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E2LogY * q11EdgeS005G030082E2LogP6) / ((1 : Rat) - (q11EdgeS005G030082E2LogY ^ 2))))) + ((q11EdgeS005G030082E2LogUp - q11EdgeS005G030082E2LogDown) / q11EdgeS005G030082E2LogDown)) + ((q11EdgeS005G030082E2LogK : Rat) * L2.hi))) = q11EdgeS005G030082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082E2LogValue : QI := ⟨((1608878185263 : Rat) / 1099511627776), ((1608878185265 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082E2LogValue_exact : logI q11EdgeS005G030082E2LogArgument = q11EdgeS005G030082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082E2LogArgument q11EdgeS005G030082E2LogK q11EdgeS005G030082E2LogPositive q11EdgeS005G030082E2LogValue q11EdgeS005G030082E2LogK_exact q11EdgeS005G030082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E2LogArgument = N3.frac (2368228496380610575779701320871508925933799521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (2368228496380610575779701320871508925933799521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082E2LogPositive.lo = N3.frac (1608878185263) (1099511627776) := by simp only [q11EdgeS005G030082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082E2LogPositive.hi = N3.frac (1608878185265) (1099511627776) := by simp only [q11EdgeS005G030082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082E2LogValue.lo = N3.frac (1608878185263) (1099511627776) := by simp only [q11EdgeS005G030082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082E2LogValue.hi = N3.frac (1608878185265) (1099511627776) := by simp only [q11EdgeS005G030082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1608878185263 : Int) * 1099511627776 = (1608878185263 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082E2LogPositive.lo = q11EdgeS005G030082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1608878185265 : Int) * 1099511627776 = (1608878185265 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082E2LogPositive.hi = q11EdgeS005G030082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082E2AtanMagnitude : Rat := ((47148102219077203241039 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082E2AtanReduced : Rat := ((12053420822325000000000 : Rat) / 47148102219077203241039)
def q11EdgeS005G030082E2AtanRatio : Rat := ((1065581070222796758961 : Rat) / 200645829698633812964156)
def q11EdgeS005G030082E2AtanDown : Rat := ((2919619059 : Rat) / 549755813888)
def q11EdgeS005G030082E2AtanUp : Rat := ((5839238119 : Rat) / 1099511627776)
def q11EdgeS005G030082E2AtanIndex : Nat := 1
theorem q11EdgeS005G030082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082E2AtanArgument = q11EdgeS005G030082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082E2AtanArgument = N3.frac (-47148102219077203241039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-47148102219077203241039 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082E2AtanArgument) = N3.frac (47148102219077203241039) (12053420822325000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-47148102219077203241039) (12053420822325000000000))
  have hBridge8 : q11EdgeS005G030082E2AtanMagnitude = N3.frac (47148102219077203241039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (47148102219077203241039 : Int) * 12053420822325000000000 = (47148102219077203241039 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082E2AtanArgument) = q11EdgeS005G030082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082E2AtanMagnitude = q11EdgeS005G030082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G030082E2AtanMagnitude = N3.frac (47148102219077203241039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12053420822325000000000 < (47148102219077203241039 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12053420822325000000000 * (47148102219077203241039 : Int) = (12053420822325000000000 : Int) * 1 * (47148102219077203241039 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082E2AtanMagnitude) = N3.frac (12053420822325000000000) (47148102219077203241039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082E2AtanReduced = N3.frac (12053420822325000000000) (47148102219077203241039) := by simp only [q11EdgeS005G030082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12053420822325000000000 : Int) * 47148102219077203241039 = (12053420822325000000000 : Int) * 47148102219077203241039 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082E2AtanMagnitude) = q11EdgeS005G030082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082E2AtanIndex_exact : atIdx q11EdgeS005G030082E2AtanReduced = q11EdgeS005G030082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G030082E2AtanReduced = N3.frac (12053420822325000000000) (47148102219077203241039) := by simp only [q11EdgeS005G030082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (47148102219077203241039 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 47148102219077203241039 ≤ (12053420822325000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (47148102219077203241039 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12053420822325000000000 : Int) * 8 < (3 : Int) * 47148102219077203241039 := by decide +kernel
  have hBridge25 : q11EdgeS005G030082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G030082E2AtanIndex]
theorem q11EdgeS005G030082E2AtanRatio_exact : (q11EdgeS005G030082E2AtanReduced - (q11EdgeS005G030082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082E2AtanReduced * ((q11EdgeS005G030082E2AtanIndex : Rat) / 4)) = q11EdgeS005G030082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G030082E2AtanReduced = N3.frac (12053420822325000000000) (47148102219077203241039) := by simp only [q11EdgeS005G030082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G030082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G030082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (188592408876308812964156 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12053420822325000000000 : Int) * 4 - (1 : Int) * 47148102219077203241039) * (188592408876308812964156 : Int) = (1065581070222796758961 : Int) * 47148102219077203241039 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082E2AtanReduced - ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1065581070222796758961) (188592408876308812964156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12053420822325000000000 : Int) * (1 : Int) * (47148102219077203241039 : Int) = (3013355205581250000000 : Int) * 47148102219077203241039 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082E2AtanReduced * ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3013355205581250000000) (47148102219077203241039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 47148102219077203241039 + (3013355205581250000000 : Int) * 1) * (47148102219077203241039 : Int) = (50161457424658453241039 : Int) * 1 * 47148102219077203241039 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082E2AtanReduced * ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (50161457424658453241039) (47148102219077203241039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (188592408876308812964156 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (47148102219077203241039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (200645829698633812964156 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50161457424658453241039 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1065581070222796758961 : Int) * 47148102219077203241039 * (200645829698633812964156 : Int) = (1065581070222796758961 : Int) * 188592408876308812964156 * (50161457424658453241039 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082E2AtanReduced - ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082E2AtanReduced * ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1065581070222796758961) (200645829698633812964156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082E2AtanRatio = N3.frac (1065581070222796758961) (200645829698633812964156) := by simp only [q11EdgeS005G030082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (200645829698633812964156 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (200645829698633812964156 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1065581070222796758961 : Int) * 200645829698633812964156 = (1065581070222796758961 : Int) * 200645829698633812964156 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082E2AtanReduced - ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082E2AtanReduced * ((q11EdgeS005G030082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082E2AtanDown_exact : rdn q11EdgeS005G030082E2AtanRatio = q11EdgeS005G030082E2AtanDown := by
  have hBridge1 : q11EdgeS005G030082E2AtanRatio = N3.frac (1065581070222796758961) (200645829698633812964156) := by simp only [q11EdgeS005G030082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (200645829698633812964156 : Nat) := by decide +kernel
  have hInt3 : (5839238118 : Int) * 200645829698633812964156 ≤ (1065581070222796758961 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1065581070222796758961 : Int) * 1099511627776 < ((5839238118 : Int)+1) * 200645829698633812964156 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082E2AtanRatio) = N3.frac (5839238118) 1099511627776 := root129_rdn_cert (5839238118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5839238118 : Int) * 549755813888 = (2919619059 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082E2AtanRatio) = q11EdgeS005G030082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082E2AtanUp_exact : rup q11EdgeS005G030082E2AtanRatio = q11EdgeS005G030082E2AtanUp := by
  have hBridge1 : q11EdgeS005G030082E2AtanRatio = N3.frac (1065581070222796758961) (200645829698633812964156) := by simp only [q11EdgeS005G030082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (200645829698633812964156 : Nat) := by decide +kernel
  have hInt3 : ((5839238119 : Int)-1) * 200645829698633812964156 < (1065581070222796758961 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1065581070222796758961 : Int) * 1099511627776 ≤ (5839238119 : Int) * 200645829698633812964156 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082E2AtanRatio) = N3.frac (5839238119) 1099511627776 := root129_rup_cert (5839238119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082E2AtanUp = N3.frac (5839238119) (1099511627776) := by simp only [q11EdgeS005G030082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5839238119 : Int) * 1099511627776 = (5839238119 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082E2AtanRatio) = q11EdgeS005G030082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082E2AtanH0 : Rat := ((138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G030082E2AtanH1 : Rat := ((458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G030082E2AtanH2 : Rat := ((303670721577800508251299976927271097336847476132790759334813968734722659 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G030082E2AtanH3 : Rat := ((1004760334718738199122532833227320039253293815031 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G030082E2AtanH4 : Rat := ((3324469286361183146032655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G030082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082E2AtanP1 : Rat := ((8524175449676045481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G030082E2AtanP2 : Rat := ((72661567096859812184552229430380521361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G030082E2AtanP3 : Rat := ((619379946382041140096521536486540167628140221665528019641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G030082E2AtanP4 : Rat := ((5279703332971460474692339583936664704409039536700698519936720504966177292321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G030082E2AtanP5 : Rat := ((45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G030082E2AtanP6 : Rat := ((383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G030082E2AtanH6_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 6 0 = q11EdgeS005G030082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082E2AtanH5_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 5 1 = q11EdgeS005G030082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8524175449676045481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH6)) = q11EdgeS005G030082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E2AtanDown ^ 2) 5 0 q11EdgeS005G030082E2AtanH6 q11EdgeS005G030082E2AtanH5 q11EdgeS005G030082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89e72a047de5fdf5 : q11EdgeS005G030082E2AtanH4 = N3.frac (3324469286361183146032655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanH4_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 4 2 = q11EdgeS005G030082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH4 = N3.frac (3324469286361183146032655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89e72a047de5fdf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8524175449676045481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-8524175449676045481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH5) = N3.frac (-8524175449676045481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-8524175449676045481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324469286361183146032655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH5)) = N3.frac (3324469286361183146032655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324469286361183146032655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324469286361183146032655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH5)) = q11EdgeS005G030082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E2AtanDown ^ 2) 4 1 q11EdgeS005G030082E2AtanH5 q11EdgeS005G030082E2AtanH4 q11EdgeS005G030082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be46dbaadcf8a80f : q11EdgeS005G030082E2AtanH3 = N3.frac (1004760334718738199122532833227320039253293815031) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanH3_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 3 3 = q11EdgeS005G030082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH3 = N3.frac (1004760334718738199122532833227320039253293815031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_be46dbaadcf8a80f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E2AtanH4 = N3.frac (3324469286361183146032655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89e72a047de5fdf5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8524175449676045481 : Int) * (3324469286361183146032655 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-3148706608222448928641323589219537165686895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH4) = N3.frac (-3148706608222448928641323589219537165686895) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-3148706608222448928641323589219537165686895 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004760334718738199122532833227320039253293815031 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH4)) = N3.frac (1004760334718738199122532833227320039253293815031) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004760334718738199122532833227320039253293815031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004760334718738199122532833227320039253293815031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH4)) = q11EdgeS005G030082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E2AtanDown ^ 2) 3 2 q11EdgeS005G030082E2AtanH4 q11EdgeS005G030082E2AtanH3 q11EdgeS005G030082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f6fef9b547398e32 : q11EdgeS005G030082E2AtanH2 = N3.frac (303670721577800508251299976927271097336847476132790759334813968734722659) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanH2_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 2 4 = q11EdgeS005G030082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH2 = N3.frac (303670721577800508251299976927271097336847476132790759334813968734722659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6fef9b547398e32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E2AtanH3 = N3.frac (1004760334718738199122532833227320039253293815031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_be46dbaadcf8a80f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8524175449676045481 : Int) * (1004760334718738199122532833227320039253293815031 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-1223536196859679165856202583604514200263728541249818467419422489273 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH3) = N3.frac (-1223536196859679165856202583604514200263728541249818467419422489273) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-1223536196859679165856202583604514200263728541249818467419422489273 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303670721577800508251299976927271097336847476132790759334813968734722659 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH3)) = N3.frac (303670721577800508251299976927271097336847476132790759334813968734722659) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303670721577800508251299976927271097336847476132790759334813968734722659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303670721577800508251299976927271097336847476132790759334813968734722659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH3)) = q11EdgeS005G030082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E2AtanDown ^ 2) 2 3 q11EdgeS005G030082E2AtanH3 q11EdgeS005G030082E2AtanH2 q11EdgeS005G030082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_896910dea25faaad : q11EdgeS005G030082E2AtanH1 = N3.frac (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanH1_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 1 5 = q11EdgeS005G030082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH1 = N3.frac (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_896910dea25faaad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E2AtanH2 = N3.frac (303670721577800508251299976927271097336847476132790759334813968734722659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6fef9b547398e32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-8524175449676045481 : Int) * (303670721577800508251299976927271097336847476132790759334813968734722659 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-2588542509658896854890134409180505308263130430125235325601717352037636033210583432405253979 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH2) = N3.frac (-2588542509658896854890134409180505308263130430125235325601717352037636033210583432405253979) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-2588542509658896854890134409180505308263130430125235325601717352037636033210583432405253979 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH2)) = N3.frac (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH2)) = q11EdgeS005G030082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E2AtanDown ^ 2) 1 4 q11EdgeS005G030082E2AtanH2 q11EdgeS005G030082E2AtanH1 q11EdgeS005G030082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b9d91ed109f14b0 : q11EdgeS005G030082E2AtanH0 = N3.frac (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanH0_exact : hsum (-q11EdgeS005G030082E2AtanDown ^ 2) 0 6 = q11EdgeS005G030082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge8 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (-8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E2AtanH0 = N3.frac (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b9d91ed109f14b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E2AtanH1 = N3.frac (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_896910dea25faaad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-8524175449676045481 : Int) * (458895699121104048823990774281637170605750010333771742837332915278498906302584861418698545103343 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-1303902484136680124800372514757431502847383508929425570988594841829083470048143427671214120627685989581465571047661 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH1) = N3.frac (-1303902484136680124800372514757431502847383508929425570988594841829083470048143427671214120627685989581465571047661) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-1303902484136680124800372514757431502847383508929425570988594841829083470048143427671214120627685989581465571047661 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH1)) = N3.frac (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082E2AtanDown ^ 2)) * q11EdgeS005G030082E2AtanH1)) = q11EdgeS005G030082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E2AtanDown ^ 2) 0 5 q11EdgeS005G030082E2AtanH1 q11EdgeS005G030082E2AtanH0 q11EdgeS005G030082E2AtanH1_exact hBridge33
theorem q11EdgeS005G030082E2AtanP0_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4cada3ac02fb9b2 : q11EdgeS005G030082E2AtanP1 = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanP1_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP1 = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b4cada3ac02fb9b2
  have hBridge2 : q11EdgeS005G030082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge10 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8524175449676045481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E2AtanP0 * (q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8524175449676045481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (8524175449676045481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E2AtanP0 * (q11EdgeS005G030082E2AtanDown ^ 2)) = q11EdgeS005G030082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2AtanDown ^ 2) 0 q11EdgeS005G030082E2AtanP0 q11EdgeS005G030082E2AtanP1 q11EdgeS005G030082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dce59d5b6284bf34 : q11EdgeS005G030082E2AtanP2 = N3.frac (72661567096859812184552229430380521361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanP2_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP2 = N3.frac (72661567096859812184552229430380521361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dce59d5b6284bf34
  have hBridge2 : q11EdgeS005G030082E2AtanP1 = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b4cada3ac02fb9b2
  have hBridge3 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge10 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8524175449676045481 : Int) * (8524175449676045481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (72661567096859812184552229430380521361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E2AtanP1 * (q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (72661567096859812184552229430380521361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72661567096859812184552229430380521361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (72661567096859812184552229430380521361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E2AtanP1 * (q11EdgeS005G030082E2AtanDown ^ 2)) = q11EdgeS005G030082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2AtanDown ^ 2) 1 q11EdgeS005G030082E2AtanP1 q11EdgeS005G030082E2AtanP2 q11EdgeS005G030082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e499ec23784437ab : q11EdgeS005G030082E2AtanP3 = N3.frac (619379946382041140096521536486540167628140221665528019641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanP3_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP3 = N3.frac (619379946382041140096521536486540167628140221665528019641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e499ec23784437ab
  have hBridge2 : q11EdgeS005G030082E2AtanP2 = N3.frac (72661567096859812184552229430380521361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dce59d5b6284bf34
  have hBridge3 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge10 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72661567096859812184552229430380521361 : Int) * (8524175449676045481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (619379946382041140096521536486540167628140221665528019641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E2AtanP2 * (q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (619379946382041140096521536486540167628140221665528019641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619379946382041140096521536486540167628140221665528019641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (619379946382041140096521536486540167628140221665528019641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E2AtanP2 * (q11EdgeS005G030082E2AtanDown ^ 2)) = q11EdgeS005G030082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2AtanDown ^ 2) 2 q11EdgeS005G030082E2AtanP2 q11EdgeS005G030082E2AtanP3 q11EdgeS005G030082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_749df1f74d03a04d : q11EdgeS005G030082E2AtanP4 = N3.frac (5279703332971460474692339583936664704409039536700698519936720504966177292321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanP4_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP4 = N3.frac (5279703332971460474692339583936664704409039536700698519936720504966177292321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_749df1f74d03a04d
  have hBridge2 : q11EdgeS005G030082E2AtanP3 = N3.frac (619379946382041140096521536486540167628140221665528019641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e499ec23784437ab
  have hBridge3 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge10 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619379946382041140096521536486540167628140221665528019641 : Int) * (8524175449676045481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5279703332971460474692339583936664704409039536700698519936720504966177292321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E2AtanP3 * (q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (5279703332971460474692339583936664704409039536700698519936720504966177292321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5279703332971460474692339583936664704409039536700698519936720504966177292321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5279703332971460474692339583936664704409039536700698519936720504966177292321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E2AtanP3 * (q11EdgeS005G030082E2AtanDown ^ 2)) = q11EdgeS005G030082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2AtanDown ^ 2) 3 q11EdgeS005G030082E2AtanP3 q11EdgeS005G030082E2AtanP4 q11EdgeS005G030082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ec618dfee817cc8 : q11EdgeS005G030082E2AtanP5 = N3.frac (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanP5_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP5 = N3.frac (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ec618dfee817cc8
  have hBridge2 : q11EdgeS005G030082E2AtanP4 = N3.frac (5279703332971460474692339583936664704409039536700698519936720504966177292321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_749df1f74d03a04d
  have hBridge3 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge10 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5279703332971460474692339583936664704409039536700698519936720504966177292321 : Int) * (8524175449676045481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E2AtanP4 * (q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E2AtanP4 * (q11EdgeS005G030082E2AtanDown ^ 2)) = q11EdgeS005G030082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2AtanDown ^ 2) 4 q11EdgeS005G030082E2AtanP4 q11EdgeS005G030082E2AtanP5 q11EdgeS005G030082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e29811e41a098e75 : q11EdgeS005G030082E2AtanP6 = N3.frac (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanP6_exact : (q11EdgeS005G030082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G030082E2AtanP6 = N3.frac (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e29811e41a098e75
  have hBridge2 : q11EdgeS005G030082E2AtanP5 = N3.frac (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ec618dfee817cc8
  have hBridge3 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2919619059 : Int) * (2919619059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8524175449676045481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E2AtanDown ^ 2) = (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanDown) := pow_two q11EdgeS005G030082E2AtanDown
  have hBridge10 : (q11EdgeS005G030082E2AtanDown ^ 2) = N3.frac (8524175449676045481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45005117532488115175322321065649663085306179236042360739132070845954179353926386643447428051401 : Int) * (8524175449676045481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E2AtanP5 * (q11EdgeS005G030082E2AtanDown ^ 2)) = N3.frac (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E2AtanP5 * (q11EdgeS005G030082E2AtanDown ^ 2)) = q11EdgeS005G030082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E2AtanDown ^ 2) 5 q11EdgeS005G030082E2AtanP5 q11EdgeS005G030082E2AtanP6 q11EdgeS005G030082E2AtanP5_exact hBridge19
def q11EdgeS005G030082E2AtanSeries : QI := ⟨((1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587 : Rat) / (715 * 2 ^ 507)), ((1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G030082E2AtanShifted : QI := ⟨((7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219 : Rat) / (68187713623046875 * 2 ^ 507)), ((7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G030082E2AtanPositive : QI := ⟨((37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987 : Rat) / (68187713623046875 * 2 ^ 507)), ((37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G030082E2AtanValue : QI := ⟨((-362978188573 : Rat) / 274877906944), ((-725956377145 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ad0e2047468fa861 : q11EdgeS005G030082E2AtanSeries.lo = N3.frac (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11b9d39172974e95 : q11EdgeS005G030082E2AtanSeries.hi = N3.frac (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanSeries_exact : atser q11EdgeS005G030082E2AtanRatio = q11EdgeS005G030082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082E2AtanRatio q11EdgeS005G030082E2AtanDown q11EdgeS005G030082E2AtanUp q11EdgeS005G030082E2AtanH0 q11EdgeS005G030082E2AtanP6 q11EdgeS005G030082E2AtanSeries
    q11EdgeS005G030082E2AtanDown_exact q11EdgeS005G030082E2AtanUp_exact q11EdgeS005G030082E2AtanH0_exact q11EdgeS005G030082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E2AtanDown = N3.frac (2919619059) (549755813888) := by simp only [q11EdgeS005G030082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082E2AtanUp = N3.frac (5839238119) (1099511627776) := by simp only [q11EdgeS005G030082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082E2AtanH0 = N3.frac (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b9d91ed109f14b0
  have hBridge7 : q11EdgeS005G030082E2AtanP6 = N3.frac (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e29811e41a098e75
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (2919619059 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (2919619059 : Int) * (138693757908824430147097420779990763162377834848529442845607004188103111552200133208750546003074275369649749060308944659 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (404932938954935790542279803239003677972833438382920939454685403851478665545006582298606919687231926961843677511045335254592655881 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanH0) = N3.frac (404932938954935790542279803239003677972833438382920939454685403851478665545006582298606919687231926961843677511045335254592655881) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2919619059 : Int) * (383631517980220157591479320839990553181752084749859627310413562175873332985261156864641516214907706249271281768881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) = N3.frac (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) / (13 : Rat)) = N3.frac (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((404932938954935790542279803239003677972833438382920939454685403851478665545006582298606919687231926961843677511045335254592655881 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanH0) - ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) / (13 : Rat))) = N3.frac (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((404932938954935790542279803239003677972833438382920939454685403851478665545006582298606919687231926961843677511045335254592655881 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1120057891528151957120066561128812308449396477648673415470120345300761292953621839674396053943702079091345839113784200702979 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1590985126623933146453608938755992499162221208345906174874535025440287608615194249971000230326558306977541509962502221650279660478474840645903741912282277 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanH0) + ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) / (13 : Rat))) = N3.frac (1590985126623933146453608938755992499162221208345906174874535025440287608615194249971000230326558306977541509962502221650279660478474840645903741912282277) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5839238119 : Int) * 549755813888 - (2919619059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082E2AtanUp - q11EdgeS005G030082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((1590985126623933146453608938755992499162221208345906174874535025440287608615194249971000230326558306977541509962502221650279660478474840645903741912282277 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanH0) + ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G030082E2AtanUp - q11EdgeS005G030082E2AtanDown)) = N3.frac (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082E2AtanSeries.lo = N3.frac (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad0e2047468fa861
  have hBridge52 : q11EdgeS005G030082E2AtanSeries.hi = N3.frac (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11b9d39172974e95
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanH0) - ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) / (13 : Rat))) = q11EdgeS005G030082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanH0) + ((q11EdgeS005G030082E2AtanDown * q11EdgeS005G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G030082E2AtanUp - q11EdgeS005G030082E2AtanDown)) = q11EdgeS005G030082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5497654fee89fd06 : q11EdgeS005G030082E2AtanShifted.lo = N3.frac (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d77cd8eff6270094 : q11EdgeS005G030082E2AtanShifted.hi = N3.frac (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanShifted_exact : atanS q11EdgeS005G030082E2AtanReduced = q11EdgeS005G030082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082E2AtanReduced q11EdgeS005G030082E2AtanRatio q11EdgeS005G030082E2AtanIndex q11EdgeS005G030082E2AtanSeries q11EdgeS005G030082E2AtanShifted
    q11EdgeS005G030082E2AtanIndex_exact q11EdgeS005G030082E2AtanRatio_exact q11EdgeS005G030082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082E2AtanSeries.lo = N3.frac (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad0e2047468fa861
  have hBridge9 : q11EdgeS005G030082E2AtanSeries.hi = N3.frac (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11b9d39172974e95
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (1590985126623933146453608938632786131094124493062698853150365671510853996073840174269286992343474564752643107598318655716472431778426798343387479834954587 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G030082E2AtanSeries.lo) = N3.frac (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (1590985126896400213528307967740104073784061285080555548898638342440323891102027842897774207180320375299123145628917780213732509034412987937247873259205797 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G030082E2AtanSeries.hi) = N3.frac (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082E2AtanShifted.lo = N3.frac (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5497654fee89fd06
  have hBridge21 : q11EdgeS005G030082E2AtanShifted.hi = N3.frac (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d77cd8eff6270094
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G030082E2AtanSeries.lo) = q11EdgeS005G030082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G030082E2AtanSeries.hi) = q11EdgeS005G030082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9e16aef27798e521 : q11EdgeS005G030082E2AtanPositive.lo = N3.frac (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5b247ed1408d165 : q11EdgeS005G030082E2AtanPositive.hi = N3.frac (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E2AtanPositive_exact : atanP q11EdgeS005G030082E2AtanMagnitude = q11EdgeS005G030082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082E2AtanMagnitude q11EdgeS005G030082E2AtanReduced q11EdgeS005G030082E2AtanShifted q11EdgeS005G030082E2AtanPositive
    q11EdgeS005G030082E2AtanReduced_exact q11EdgeS005G030082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E2AtanMagnitude = N3.frac (47148102219077203241039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12053420822325000000000 < (47148102219077203241039 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082E2AtanShifted.lo = N3.frac (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5497654fee89fd06
  have hBridge24 : q11EdgeS005G030082E2AtanShifted.hi = N3.frac (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d77cd8eff6270094
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (7150828035146430457156830770409801075751136073104432002186610513051443884566847049558266178587456481220075950600897211090935481980492451991899820710334331589693502701973 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082E2AtanShifted.hi) = N3.frac (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (7150828035120445972706122338595928952931507258967432829540087339620315146726651458523872529969639800209609012989323741793320585595424055901259989161413693281694725914219 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082E2AtanShifted.lo) = N3.frac (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082E2AtanPositive.lo = N3.frac (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e16aef27798e521
  have hBridge46 : q11EdgeS005G030082E2AtanPositive.hi = N3.frac (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5b247ed1408d165
  have hInt47 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082E2AtanShifted.hi) = q11EdgeS005G030082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082E2AtanShifted.lo) = q11EdgeS005G030082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082E2AtanValue_exact : atanI q11EdgeS005G030082E2AtanArgument = q11EdgeS005G030082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082E2AtanArgument q11EdgeS005G030082E2AtanMagnitude q11EdgeS005G030082E2AtanPositive q11EdgeS005G030082E2AtanValue
    q11EdgeS005G030082E2AtanMagnitude_exact q11EdgeS005G030082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E2AtanArgument = N3.frac (-47148102219077203241039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-47148102219077203241039 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082E2AtanPositive.lo = N3.frac (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e16aef27798e521
  have hBridge10 : q11EdgeS005G030082E2AtanPositive.hi = N3.frac (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5b247ed1408d165
  have hBridge11 : (-q11EdgeS005G030082E2AtanPositive.hi) = N3.frac (-37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501) (((68187713623046875 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : (-1451912754292 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (-37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6827857861716516984300119151486699260375733910124013449159992232497798427846148601125272131819480834085532115799900198469920742765431415417323676716661234318194428084224 rfl
  have hInt14 : (-37727204304716516394850870096593918114662128186528610851855586424862692047488841555269203024054052757277826031367275167691852833309188781839022569973262118793052048900501 : Int) * 1099511627776 < ((-1451912754292 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21742384870775443917304258695580358769835436291545802523503012261993603725832346354215769323417597685969203957823213214269219130651414971705844014035338765681805571915775 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082E2AtanPositive.hi)) = N3.frac (-1451912754292) 1099511627776 := root129_rdn_cert (-1451912754292 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082E2AtanPositive.lo) = N3.frac (-37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987) (((68187713623046875 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((-1451912754290 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (-37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6827858081609715646522933602124203789031361504122825429941329076637541080777433874853992602130817959495859104093440509099993187950852137423843198265032508539191938777087 rfl
  have hInt19 : (-37727204304690531910257310451117586187334477483156276389058007400423214229785330941762352364667843601490653886479516305793964256556004818684687039057257248549437433658987 : Int) * 1099511627776 ≤ (-1451912754290 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21742384650882245255081444244942854241179808697546990542721675417853861072901061080487048853106260560558876969529672903639146685465994249699324492486967491460808061222912 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082E2AtanPositive.lo)) = N3.frac (-1451912754290) 1099511627776 := root129_rup_cert (-1451912754290 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082E2AtanValue.lo = N3.frac (-362978188573) (274877906944) := by simp only [q11EdgeS005G030082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082E2AtanValue.hi = N3.frac (-725956377145) (549755813888) := by simp only [q11EdgeS005G030082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1451912754292 : Int) * 274877906944 = (-362978188573 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082E2AtanPositive.hi)) = q11EdgeS005G030082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1451912754290 : Int) * 549755813888 = (-725956377145 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082E2AtanPositive.lo)) = q11EdgeS005G030082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082E2 : EV := ⟨⟨((-38315449151 : Rat) / 274877906944), ((-19157724575 : Rat) / 137438953472)⟩, ⟨((1608878185263 : Rat) / 2199023255552), ((1608878185265 : Rat) / 2199023255552)⟩, ⟨((-362978188573 : Rat) / 274877906944), ((-725956377145 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G030082E2AtU_exact : edge q11EdgeS005G030082E2U q11EdgeS005G030082Y = q11EdgeS005G030082E2 := by
  refine q11Edge082_exact q11EdgeS005G030082E2U q11EdgeS005G030082Y q11EdgeS005G030082E2LogArgument q11EdgeS005G030082E2AtanArgument q11EdgeS005G030082E2LogValue q11EdgeS005G030082E2AtanValue q11EdgeS005G030082E2
    q11EdgeS005G030082E2LogArgument_exact q11EdgeS005G030082E2AtanArgument_exact q11EdgeS005G030082E2LogValue_exact q11EdgeS005G030082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E2U = N3.frac (-47148102219077203241039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (23413567211923171445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-47148102219077203241039 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082E2LogValue.lo = N3.frac (1608878185263) (1099511627776) := by simp only [q11EdgeS005G030082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082E2LogValue.hi = N3.frac (1608878185265) (1099511627776) := by simp only [q11EdgeS005G030082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1608878185263 : Int) * (2199023255552 : Int) = (1608878185263 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) = N3.frac (1608878185263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1608878185265 : Int) * (2199023255552 : Int) = (1608878185265 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) = N3.frac (1608878185265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082E2AtanValue.lo = N3.frac (-362978188573) (274877906944) := by simp only [q11EdgeS005G030082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082E2AtanValue.hi = N3.frac (-725956377145) (549755813888) := by simp only [q11EdgeS005G030082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1608878185265 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-590145070287 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) - (1 : Rat)) = N3.frac (-590145070287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-47148102219077203241039 : Int) * (-590145070287 : Int) * (51486978794448856381888544112640000 : Int) = (27824220097975976778962344857908193 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) - (1 : Rat))) = N3.frac (27824220097975976778962344857908193) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-362978188573 : Int) * (20112101091581584524175212544 : Int) = (-13672277675611276807163203125 : Int) * 4682713442384634289 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.lo) = N3.frac (-13672277675611276807163203125) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((27824220097975976778962344857908193 : Int) * 20112101091581584524175212544 + (-13672277675611276807163203125 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (-7176810751588891847375455142091807 : Int) * 51486978794448856381888544112640000 * 20112101091581584524175212544 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.lo)) = N3.frac (-7176810751588891847375455142091807) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1608878185263 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-590145070289 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) - (1 : Rat)) = N3.frac (-590145070289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-47148102219077203241039 : Int) * (-590145070289 : Int) * (51486978794448856381888544112640000 : Int) = (27824220098070272983400499264390271 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) - (1 : Rat))) = N3.frac (27824220098070272983400499264390271) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-725956377145 : Int) * (40224202183163169048350425088 : Int) = (-27344555351184886674256640625 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.hi) = N3.frac (-27344555351184886674256640625) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((27824220098070272983400499264390271 : Int) * 40224202183163169048350425088 + (-27344555351184886674256640625 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (-7176810751446381959648000735609729 : Int) * 51486978794448856381888544112640000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.hi)) = N3.frac (-7176810751446381959648000735609729) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt79 : (-153261796604 : Int) * 51486978794448856381888544112640000 ≤ (-7176810751588891847375455142091807 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-7176810751588891847375455142091807 : Int) * 1099511627776 < ((-153261796604 : Int)+1) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.lo))) = N3.frac (-153261796604) 1099511627776 := root129_rdn_cert (-153261796604 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt83 : ((-153261796600 : Int)-1) * 51486978794448856381888544112640000 < (-7176810751446381959648000735609729 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-7176810751446381959648000735609729 : Int) * 1099511627776 ≤ (-153261796600 : Int) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.hi))) = N3.frac (-153261796600) 1099511627776 := root129_rup_cert (-153261796600 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082E2.g.lo = N3.frac (-38315449151) (274877906944) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-153261796604 : Int) * 274877906944 = (-38315449151 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.lo))) = q11EdgeS005G030082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082E2.g.hi = N3.frac (-19157724575) (137438953472) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-153261796600 : Int) * 137438953472 = (-19157724575 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E2AtanValue.hi))) = q11EdgeS005G030082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082E2.l.lo = N3.frac (1608878185263) (2199023255552) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1608878185263 : Int) * 2199023255552 = (1608878185263 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.lo) = q11EdgeS005G030082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082E2.l.hi = N3.frac (1608878185265) (2199023255552) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1608878185265 : Int) * 2199023255552 = (1608878185265 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E2LogValue.hi) = q11EdgeS005G030082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082E2.a.lo = N3.frac (-362978188573) (274877906944) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-362978188573 : Int) * 274877906944 = (-362978188573 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082E2AtanValue.lo = q11EdgeS005G030082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082E2.a.hi = N3.frac (-725956377145) (549755813888) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-725956377145 : Int) * 549755813888 = (-725956377145 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082E2AtanValue.hi = q11EdgeS005G030082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082E2_exact : edge (q11EdgeS005G030082X - 2) q11EdgeS005G030082Y = q11EdgeS005G030082E2 := by
  rw [q11EdgeS005G030082E2U_exact]
  exact q11EdgeS005G030082E2AtU_exact

end Li2Lean.P0.Q11Data
end
