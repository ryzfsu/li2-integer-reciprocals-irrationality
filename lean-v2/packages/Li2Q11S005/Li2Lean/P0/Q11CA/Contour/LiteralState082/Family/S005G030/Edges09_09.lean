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

def q11EdgeS005G030082F00U : Rat := ((11385815810730725371461 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082F00LogArgument : Rat := ((274921755195943644293237137765316816433274521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082F00AtanArgument : Rat := ((3795271936910241790487 : Rat) / 4017806940775000000000)
theorem q11EdgeS005G030082F00U_exact : q11EdgeS005G030082X + frequencyEdge 0 = q11EdgeS005G030082F00U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 2 + (1 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (11385815810730725371461 : Int) * 23413567211923171445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X + frequencyEdge 0) = N3.frac (11385815810730725371461) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082F00U = N3.frac (11385815810730725371461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11385815810730725371461 : Int) * 23413567211923171445000 = (11385815810730725371461 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X + frequencyEdge 0) = q11EdgeS005G030082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082F00LogArgument_exact : q11EdgeS005G030082F00U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082F00LogArgument := by
  have hBridge1 : q11EdgeS005G030082F00U = N3.frac (11385815810730725371461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11385815810730725371461 : Int) * (11385815810730725371461 : Int) * (548195129587243791871419225306863388025000000 : Int) = (129636801675885765074831512765316816433274521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00U * q11EdgeS005G030082F00U) = N3.frac (129636801675885765074831512765316816433274521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00U ^ 2) = (q11EdgeS005G030082F00U * q11EdgeS005G030082F00U) := pow_two q11EdgeS005G030082F00U
  have hBridge8 : (q11EdgeS005G030082F00U ^ 2) = N3.frac (129636801675885765074831512765316816433274521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((129636801675885765074831512765316816433274521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (274921755195943644293237137765316816433274521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082F00U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (274921755195943644293237137765316816433274521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082F00LogArgument = N3.frac (274921755195943644293237137765316816433274521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (274921755195943644293237137765316816433274521 : Int) * 548195129587243791871419225306863388025000000 = (274921755195943644293237137765316816433274521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082F00U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082F00AtanArgument_exact : q11EdgeS005G030082F00U / q11EdgeS005G030082Y = q11EdgeS005G030082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G030082F00U = N3.frac (11385815810730725371461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11385815810730725371461 : Int) * 4682713442384634289 * (4017806940775000000000 : Int) = (3795271936910241790487 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00U / q11EdgeS005G030082Y) = N3.frac (3795271936910241790487) (4017806940775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082F00AtanArgument = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3795271936910241790487 : Int) * 4017806940775000000000 = (3795271936910241790487 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F00U / q11EdgeS005G030082Y) = q11EdgeS005G030082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082F00LogK : Int := -1
def q11EdgeS005G030082F00LogDown : Rat := ((1102817775101 : Rat) / 1099511627776)
def q11EdgeS005G030082F00LogUp : Rat := ((551408887551 : Rat) / 549755813888)
def q11EdgeS005G030082F00LogY : Rat := ((3306147325 : Rat) / 2202329402877)
theorem q11EdgeS005G030082F00LogK_exact : logRed q11EdgeS005G030082F00LogArgument = q11EdgeS005G030082F00LogK := by
  have hBridge1 : q11EdgeS005G030082F00LogArgument = N3.frac (274921755195943644293237137765316816433274521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-216151860072738139188517435594627100506492119 : Int) * 274921755195943644293237137765316816433274521 + (108400906087597543996742197682274871887678970 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082F00LogArgument.num = (274921755195943644293237137765316816433274521 : Int) ∧ q11EdgeS005G030082F00LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-216151860072738139188517435594627100506492119) (108400906087597543996742197682274871887678970) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 274921755195943644293237137765316816433274521 := by decide +kernel
  have hInt6 : (274921755195943644293237137765316816433274521 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 274921755195943644293237137765316816433274521 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274921755195943644293237137765316816433274521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (274921755195943644293237137765316816433274521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082F00LogArgument / pow2z (-1 : Int)) = N3.frac (274921755195943644293237137765316816433274521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (274097564793621895935709612653431694012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (274921755195943644293237137765316816433274521 : Int) * 3 ≤ (4 : Int) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082F00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (274097564793621895935709612653431694012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 274097564793621895935709612653431694012500000 ≤ (274921755195943644293237137765316816433274521 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082F00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (147 : Int) - 148 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 274921755195943644293237137765316816433274521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G030082F00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G030082F00LogDown_exact : rdn (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK) = q11EdgeS005G030082F00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G030082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G030082F00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G030082F00LogArgument = N3.frac (274921755195943644293237137765316816433274521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274921755195943644293237137765316816433274521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (274921755195943644293237137765316816433274521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK) = N3.frac (274921755195943644293237137765316816433274521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (274097564793621895935709612653431694012500000 : Nat) := by decide +kernel
  have hInt18 : (1102817775101 : Int) * 274097564793621895935709612653431694012500000 ≤ (274921755195943644293237137765316816433274521 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (274921755195943644293237137765316816433274521 : Int) * 1099511627776 < ((1102817775101 : Int)+1) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK)) = N3.frac (1102817775101) 1099511627776 := root129_rdn_cert (1102817775101 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082F00LogDown = N3.frac (1102817775101) (1099511627776) := by simp only [q11EdgeS005G030082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102817775101 : Int) * 1099511627776 = (1102817775101 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK)) = q11EdgeS005G030082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G030082F00LogUp_exact : rup (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK) = q11EdgeS005G030082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G030082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G030082F00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G030082F00LogArgument = N3.frac (274921755195943644293237137765316816433274521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274921755195943644293237137765316816433274521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (274921755195943644293237137765316816433274521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK) = N3.frac (274921755195943644293237137765316816433274521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (274097564793621895935709612653431694012500000 : Nat) := by decide +kernel
  have hInt25 : ((1102817775102 : Int)-1) * 274097564793621895935709612653431694012500000 < (274921755195943644293237137765316816433274521 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (274921755195943644293237137765316816433274521 : Int) * 1099511627776 ≤ (1102817775102 : Int) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK)) = N3.frac (1102817775102) 1099511627776 := root129_rup_cert (1102817775102 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G030082F00LogUp = N3.frac (551408887551) (549755813888) := by simp only [q11EdgeS005G030082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1102817775102 : Int) * 549755813888 = (551408887551 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G030082F00LogArgument / pow2z q11EdgeS005G030082F00LogK)) = q11EdgeS005G030082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G030082F00LogY_exact : logCoordinate q11EdgeS005G030082F00LogDown = q11EdgeS005G030082F00LogY := by
  have hBridge1 : q11EdgeS005G030082F00LogDown = N3.frac (1102817775101) (1099511627776) := by simp only [q11EdgeS005G030082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1102817775101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (3306147325 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082F00LogDown - (1 : Rat)) = N3.frac (3306147325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1102817775101 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2202329402877 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F00LogDown + (1 : Rat)) = N3.frac (2202329402877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3306147325 : Int) * 1099511627776 * (2202329402877 : Int) = (3306147325 : Int) * 1099511627776 * (2202329402877 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082F00LogDown - (1 : Rat)) / (q11EdgeS005G030082F00LogDown + (1 : Rat))) = N3.frac (3306147325) (2202329402877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082F00LogDown = ((q11EdgeS005G030082F00LogDown - (1 : Rat)) / (q11EdgeS005G030082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082F00LogDown = N3.frac (3306147325) (2202329402877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3306147325 : Int) * 2202329402877 = (3306147325 : Int) * 2202329402877 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082F00LogDown = q11EdgeS005G030082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082F00LogH0 : Rat := ((68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116 : Rat) / 68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991)
def q11EdgeS005G030082F00LogH1 : Rat := ((4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093 : Rat) / 14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279)
def q11EdgeS005G030082F00LogH2 : Rat := ((2928625446687743499657460980354538016536948141126557255891789637288087602976 : Rat) / 14643103662020530980645543938528122306361721802247762676977997624395185936755)
def q11EdgeS005G030082F00LogH3 : Rat := ((86258380442621781967263469182755457176547045325517 : Rat) / 603807604735080419627833250093378223230999368921119)
def q11EdgeS005G030082F00LogH4 : Rat := ((1976033376371607725057372 : Rat) / 17784267595514065711549473)
def q11EdgeS005G030082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F00LogP1 : Rat := ((10930610134604655625 : Rat) / 4850254798776563375877129)
def q11EdgeS005G030082F00LogP2 : Rat := ((119478237914722007760775815924844140625 : Rat) / 23524971613055081284201295458183567138870105282641)
def q11EdgeS005G030082F00LogP3 : Rat := ((1305970038215366594442987713554066697349067680627197265625 : Rat) / 114102106457302838810225017702816537452169260796735813067361020449832617689)
def q11EdgeS005G030082F00LogP4 : Rat := ((14275049335206915501431975959778616861761985295492804269254653198394775390625 : Rat) / 553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881)
def q11EdgeS005G030082F00LogP5 : Rat := ((156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625 : Rat) / 2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649)
def q11EdgeS005G030082F00LogP6 : Rat := ((1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625 : Rat) / 13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721)
theorem q11EdgeS005G030082F00LogH6_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 6 0 = q11EdgeS005G030082F00LogH6 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082F00LogH5_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 5 1 = q11EdgeS005G030082F00LogH5 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10930610134604655625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4850254798776563375877129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH6)) = q11EdgeS005G030082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 5 0 q11EdgeS005G030082F00LogH6 q11EdgeS005G030082F00LogH5 q11EdgeS005G030082F00LogH6_exact hBridge32
theorem q11EdgeS005G030082F00LogH4_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 4 2 = q11EdgeS005G030082F00LogH4 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH4 = N3.frac (1976033376371607725057372) (17784267595514065711549473) := by simp only [q11EdgeS005G030082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53352802786542197134648419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10930610134604655625 : Int) * (1 : Int) * (53352802786542197134648419 : Int) = (10930610134604655625 : Int) * 4850254798776563375877129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH5) = N3.frac (10930610134604655625) (53352802786542197134648419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53352802786542197134648419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17784267595514065711549473 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53352802786542197134648419 + (10930610134604655625 : Int) * 9) * (17784267595514065711549473 : Int) = (1976033376371607725057372 : Int) * 9 * 53352802786542197134648419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH5)) = N3.frac (1976033376371607725057372) (17784267595514065711549473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17784267595514065711549473 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17784267595514065711549473 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1976033376371607725057372 : Int) * 17784267595514065711549473 = (1976033376371607725057372 : Int) * 17784267595514065711549473 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH5)) = q11EdgeS005G030082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 4 1 q11EdgeS005G030082F00LogH5 q11EdgeS005G030082F00LogH4 q11EdgeS005G030082F00LogH5_exact hBridge32
theorem q11EdgeS005G030082F00LogH3_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 3 3 = q11EdgeS005G030082F00LogH3 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH3 = N3.frac (86258380442621781967263469182755457176547045325517) (603807604735080419627833250093378223230999368921119) := by simp only [q11EdgeS005G030082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F00LogH4 = N3.frac (1976033376371607725057372) (17784267595514065711549473) := by simp only [q11EdgeS005G030082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17784267595514065711549473 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (86258229247868631375404750013339746175857052703017 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10930610134604655625 : Int) * (1976033376371607725057372 : Int) * (86258229247868631375404750013339746175857052703017 : Int) = (21599250450084551245595630815857241427517500 : Int) * 4850254798776563375877129 * 17784267595514065711549473 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH4) = N3.frac (21599250450084551245595630815857241427517500) (86258229247868631375404750013339746175857052703017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86258229247868631375404750013339746175857052703017 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (603807604735080419627833250093378223230999368921119 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 86258229247868631375404750013339746175857052703017 + (21599250450084551245595630815857241427517500 : Int) * 7) * (603807604735080419627833250093378223230999368921119 : Int) = (86258380442621781967263469182755457176547045325517 : Int) * 7 * 86258229247868631375404750013339746175857052703017 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH4)) = N3.frac (86258380442621781967263469182755457176547045325517) (603807604735080419627833250093378223230999368921119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (603807604735080419627833250093378223230999368921119 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (603807604735080419627833250093378223230999368921119 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86258380442621781967263469182755457176547045325517 : Int) * 603807604735080419627833250093378223230999368921119 = (86258380442621781967263469182755457176547045325517 : Int) * 603807604735080419627833250093378223230999368921119 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH4)) = q11EdgeS005G030082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 3 2 q11EdgeS005G030082F00LogH4 q11EdgeS005G030082F00LogH3 q11EdgeS005G030082F00LogH4_exact hBridge32
theorem q11EdgeS005G030082F00LogH2_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 2 4 = q11EdgeS005G030082F00LogH2 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH2 = N3.frac (2928625446687743499657460980354538016536948141126557255891789637288087602976) (14643103662020530980645543938528122306361721802247762676977997624395185936755) := by simp only [q11EdgeS005G030082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F00LogH3 = N3.frac (86258380442621781967263469182755457176547045325517) (603807604735080419627833250093378223230999368921119) := by simp only [q11EdgeS005G030082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (603807604735080419627833250093378223230999368921119 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2928620732404106196129108787705624461272344360449552535395599524879037187351 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10930610134604655625 : Int) * (86258380442621781967263469182755457176547045325517 : Int) * (2928620732404106196129108787705624461272344360449552535395599524879037187351 : Int) = (942856727460705670438529782711052920756135400944099238022481810083125 : Int) * 4850254798776563375877129 * 603807604735080419627833250093378223230999368921119 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH3) = N3.frac (942856727460705670438529782711052920756135400944099238022481810083125) (2928620732404106196129108787705624461272344360449552535395599524879037187351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2928620732404106196129108787705624461272344360449552535395599524879037187351 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14643103662020530980645543938528122306361721802247762676977997624395185936755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2928620732404106196129108787705624461272344360449552535395599524879037187351 + (942856727460705670438529782711052920756135400944099238022481810083125 : Int) * 5) * (14643103662020530980645543938528122306361721802247762676977997624395185936755 : Int) = (2928625446687743499657460980354538016536948141126557255891789637288087602976 : Int) * 5 * 2928620732404106196129108787705624461272344360449552535395599524879037187351 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH3)) = N3.frac (2928625446687743499657460980354538016536948141126557255891789637288087602976) (14643103662020530980645543938528122306361721802247762676977997624395185936755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14643103662020530980645543938528122306361721802247762676977997624395185936755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14643103662020530980645543938528122306361721802247762676977997624395185936755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2928625446687743499657460980354538016536948141126557255891789637288087602976 : Int) * 14643103662020530980645543938528122306361721802247762676977997624395185936755 = (2928625446687743499657460980354538016536948141126557255891789637288087602976 : Int) * 14643103662020530980645543938528122306361721802247762676977997624395185936755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH3)) = q11EdgeS005G030082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 2 3 q11EdgeS005G030082F00LogH3 q11EdgeS005G030082F00LogH2 q11EdgeS005G030082F00LogH3_exact hBridge32
theorem q11EdgeS005G030082F00LogH1_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 1 5 = q11EdgeS005G030082F00LogH1 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH1 = N3.frac (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093) (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279) := by simp only [q11EdgeS005G030082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F00LogH2 = N3.frac (2928625446687743499657460980354538016536948141126557255891789637288087602976) (14643103662020530980645543938528122306361721802247762676977997624395185936755) := by simp only [q11EdgeS005G030082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14643103662020530980645543938528122306361721802247762676977997624395185936755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10930610134604655625 : Int) * (2928625446687743499657460980354538016536948141126557255891789637288087602976 : Int) * (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) = (6402332597605227136161270049239591502287282168561163526329498739679377925214437214683241028000 : Int) * 4850254798776563375877129 * 14643103662020530980645543938528122306361721802247762676977997624395185936755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH2) = N3.frac (6402332597605227136161270049239591502287282168561163526329498739679377925214437214683241028000) (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 + (6402332597605227136161270049239591502287282168561163526329498739679377925214437214683241028000 : Int) * 3) * (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) = (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093 : Int) * 3 * 14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH2)) = N3.frac (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093) (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093 : Int) * 14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 = (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093 : Int) * 14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH2)) = q11EdgeS005G030082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 1 4 q11EdgeS005G030082F00LogH2 q11EdgeS005G030082F00LogH1 q11EdgeS005G030082F00LogH2_exact hBridge32
theorem q11EdgeS005G030082F00LogH0_exact : hsum (q11EdgeS005G030082F00LogY ^ 2) 0 6 = q11EdgeS005G030082F00LogH0 := by
  have hBridge1 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge8 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F00LogH0 = N3.frac (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116) (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991) := by simp only [q11EdgeS005G030082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F00LogH1 = N3.frac (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093) (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279) := by simp only [q11EdgeS005G030082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10930610134604655625 : Int) * (4734858656045780856992543384920210031091409193601614838016807194263552939570285568009022976150693093 : Int) * (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) = (51754894011694591523343921138341372488004757583403424565279211600831624742664378052349830998104582026753361888331098125 : Int) * 4850254798776563375877129 * 14204556761139549755296221670950482374499720718958338830559842594294439780577081060715424878728995279 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH1) = N3.frac (51754894011694591523343921138341372488004757583403424565279211600831624742664378052349830998104582026753361888331098125) (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 + (51754894011694591523343921138341372488004757583403424565279211600831624742664378052349830998104582026753361888331098125 : Int) * 1) * (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) = (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116 : Int) * 1 * 68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH1)) = N3.frac (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116) (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116 : Int) * 68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 = (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116 : Int) * 68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F00LogY ^ 2) * q11EdgeS005G030082F00LogH1)) = q11EdgeS005G030082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 0 5 q11EdgeS005G030082F00LogH1 q11EdgeS005G030082F00LogH0 q11EdgeS005G030082F00LogH1_exact hBridge32
theorem q11EdgeS005G030082F00LogP0_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F00LogP0 := by
  have hBridge1 : q11EdgeS005G030082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082F00LogP1_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F00LogP1 := by
  have hBridge1 : q11EdgeS005G030082F00LogP1 = N3.frac (10930610134604655625) (4850254798776563375877129) := by simp only [q11EdgeS005G030082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge10 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (10930610134604655625 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 1 * 4850254798776563375877129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F00LogP0 * (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10930610134604655625 : Int) * 4850254798776563375877129 = (10930610134604655625 : Int) * 4850254798776563375877129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F00LogP0 * (q11EdgeS005G030082F00LogY ^ 2)) = q11EdgeS005G030082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 0 q11EdgeS005G030082F00LogP0 q11EdgeS005G030082F00LogP1 q11EdgeS005G030082F00LogP0_exact hBridge19
theorem q11EdgeS005G030082F00LogP2_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F00LogP2 := by
  have hBridge1 : q11EdgeS005G030082F00LogP2 = N3.frac (119478237914722007760775815924844140625) (23524971613055081284201295458183567138870105282641) := by simp only [q11EdgeS005G030082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F00LogP1 = N3.frac (10930610134604655625) (4850254798776563375877129) := by simp only [q11EdgeS005G030082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge10 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge9.trans hBridge8
  have hInt11 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23524971613055081284201295458183567138870105282641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10930610134604655625 : Int) * (10930610134604655625 : Int) * (23524971613055081284201295458183567138870105282641 : Int) = (119478237914722007760775815924844140625 : Int) * 4850254798776563375877129 * 4850254798776563375877129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F00LogP1 * (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (119478237914722007760775815924844140625) (23524971613055081284201295458183567138870105282641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23524971613055081284201295458183567138870105282641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23524971613055081284201295458183567138870105282641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119478237914722007760775815924844140625 : Int) * 23524971613055081284201295458183567138870105282641 = (119478237914722007760775815924844140625 : Int) * 23524971613055081284201295458183567138870105282641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F00LogP1 * (q11EdgeS005G030082F00LogY ^ 2)) = q11EdgeS005G030082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 1 q11EdgeS005G030082F00LogP1 q11EdgeS005G030082F00LogP2 q11EdgeS005G030082F00LogP1_exact hBridge19
theorem q11EdgeS005G030082F00LogP3_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F00LogP3 := by
  have hBridge1 : q11EdgeS005G030082F00LogP3 = N3.frac (1305970038215366594442987713554066697349067680627197265625) (114102106457302838810225017702816537452169260796735813067361020449832617689) := by simp only [q11EdgeS005G030082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F00LogP2 = N3.frac (119478237914722007760775815924844140625) (23524971613055081284201295458183567138870105282641) := by simp only [q11EdgeS005G030082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge10 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge9.trans hBridge8
  have hInt11 : (23524971613055081284201295458183567138870105282641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (114102106457302838810225017702816537452169260796735813067361020449832617689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119478237914722007760775815924844140625 : Int) * (10930610134604655625 : Int) * (114102106457302838810225017702816537452169260796735813067361020449832617689 : Int) = (1305970038215366594442987713554066697349067680627197265625 : Int) * 23524971613055081284201295458183567138870105282641 * 4850254798776563375877129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F00LogP2 * (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (1305970038215366594442987713554066697349067680627197265625) (114102106457302838810225017702816537452169260796735813067361020449832617689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114102106457302838810225017702816537452169260796735813067361020449832617689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (114102106457302838810225017702816537452169260796735813067361020449832617689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1305970038215366594442987713554066697349067680627197265625 : Int) * 114102106457302838810225017702816537452169260796735813067361020449832617689 = (1305970038215366594442987713554066697349067680627197265625 : Int) * 114102106457302838810225017702816537452169260796735813067361020449832617689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F00LogP2 * (q11EdgeS005G030082F00LogY ^ 2)) = q11EdgeS005G030082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 2 q11EdgeS005G030082F00LogP2 q11EdgeS005G030082F00LogP3 q11EdgeS005G030082F00LogP2_exact hBridge19
theorem q11EdgeS005G030082F00LogP4_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F00LogP4 := by
  have hBridge1 : q11EdgeS005G030082F00LogP4 = N3.frac (14275049335206915501431975959778616861761985295492804269254653198394775390625) (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881) := by simp only [q11EdgeS005G030082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F00LogP3 = N3.frac (1305970038215366594442987713554066697349067680627197265625) (114102106457302838810225017702816537452169260796735813067361020449832617689) := by simp only [q11EdgeS005G030082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge10 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge9.trans hBridge8
  have hInt11 : (114102106457302838810225017702816537452169260796735813067361020449832617689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1305970038215366594442987713554066697349067680627197265625 : Int) * (10930610134604655625 : Int) * (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 : Int) = (14275049335206915501431975959778616861761985295492804269254653198394775390625 : Int) * 114102106457302838810225017702816537452169260796735813067361020449832617689 * 4850254798776563375877129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F00LogP3 * (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (14275049335206915501431975959778616861761985295492804269254653198394775390625) (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14275049335206915501431975959778616861761985295492804269254653198394775390625 : Int) * 553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 = (14275049335206915501431975959778616861761985295492804269254653198394775390625 : Int) * 553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F00LogP3 * (q11EdgeS005G030082F00LogY ^ 2)) = q11EdgeS005G030082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 3 q11EdgeS005G030082F00LogP3 q11EdgeS005G030082F00LogP4 q11EdgeS005G030082F00LogP3_exact hBridge19
theorem q11EdgeS005G030082F00LogP5_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F00LogP5 := by
  have hBridge1 : q11EdgeS005G030082F00LogP5 = N3.frac (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625) (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649) := by simp only [q11EdgeS005G030082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F00LogP4 = N3.frac (14275049335206915501431975959778616861761985295492804269254653198394775390625) (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881) := by simp only [q11EdgeS005G030082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge10 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge9.trans hBridge8
  have hInt11 : (553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14275049335206915501431975959778616861761985295492804269254653198394775390625 : Int) * (10930610134604655625 : Int) * (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 : Int) = (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625 : Int) * 553424289395047393063489156011057754850638469569805408982851010167315835606899262105795774495934881 * 4850254798776563375877129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F00LogP4 * (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625) (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625 : Int) * 2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 = (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625 : Int) * 2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F00LogP4 * (q11EdgeS005G030082F00LogY ^ 2)) = q11EdgeS005G030082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 4 q11EdgeS005G030082F00LogP4 q11EdgeS005G030082F00LogP5 q11EdgeS005G030082F00LogP4_exact hBridge19
theorem q11EdgeS005G030082F00LogP6_exact : (q11EdgeS005G030082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F00LogP6 := by
  have hBridge1 : q11EdgeS005G030082F00LogP6 = N3.frac (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625) (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721) := by simp only [q11EdgeS005G030082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F00LogP5 = N3.frac (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625) (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649) := by simp only [q11EdgeS005G030082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge10 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge9.trans hBridge8
  have hInt11 : (2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (156034998935394162444519419934441065684623748007056862689680388125458285031253075504302978515625 : Int) * (10930610134604655625 : Int) * (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 : Int) = (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625 : Int) * 2684248815397838170108599402938726669617650737743883189133773968451442360587151611618181974692964504640705694857428241236649 * 4850254798776563375877129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F00LogP5 * (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625) (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625 : Int) * 13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 = (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625 : Int) * 13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F00LogP5 * (q11EdgeS005G030082F00LogY ^ 2)) = q11EdgeS005G030082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00LogY ^ 2) 5 q11EdgeS005G030082F00LogP5 q11EdgeS005G030082F00LogP6 q11EdgeS005G030082F00LogP5_exact hBridge19
def q11EdgeS005G030082F00LogPositive : QI := ⟨((-758822198185 : Rat) / 1099511627776), ((-758822198183 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082F00LogPositive_exact : logPos q11EdgeS005G030082F00LogArgument q11EdgeS005G030082F00LogK = q11EdgeS005G030082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082F00LogArgument q11EdgeS005G030082F00LogK q11EdgeS005G030082F00LogDown q11EdgeS005G030082F00LogUp q11EdgeS005G030082F00LogY q11EdgeS005G030082F00LogH0 q11EdgeS005G030082F00LogP6 q11EdgeS005G030082F00LogPositive
    q11EdgeS005G030082F00LogDown_exact q11EdgeS005G030082F00LogUp_exact q11EdgeS005G030082F00LogY_exact q11EdgeS005G030082F00LogH0_exact q11EdgeS005G030082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F00LogDown = N3.frac (1102817775101) (1099511627776) := by simp only [q11EdgeS005G030082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F00LogUp = N3.frac (551408887551) (549755813888) := by simp only [q11EdgeS005G030082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F00LogY = N3.frac (3306147325) (2202329402877) := by simp only [q11EdgeS005G030082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082F00LogH0 = N3.frac (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116) (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991) := by simp only [q11EdgeS005G030082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F00LogP6 = N3.frac (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625) (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721) := by simp only [q11EdgeS005G030082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1102817775101 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2202329402877 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2202329402877 ≤ (3306147325 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3306147325 : Int) * (68895771350105191394045574686015122861558856940183918591191430469465288086694967362578056366950420390360139588035879856172116 : Int) * (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) = (227779570152961916996036797676256613358289160202846747458285316409546156388180934436749746161292350781214631285611426190504826052989700 : Int) * 2202329402877 * 68895719595211179699454051342093984520186368935426335187766865190253687255070224698200004017119422285778112834673991525073991 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0) = N3.frac (227779570152961916996036797676256613358289160202846747458285316409546156388180934436749746161292350781214631285611426190504826052989700) (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (227779570152961916996036797676256613358289160202846747458285316409546156388180934436749746161292350781214631285611426190504826052989700 : Int) * (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) = (455559140305923833992073595352513226716578320405693494916570632819092312776361868873499492322584701562429262571222852381009652105979400 : Int) * 1 * 151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) = N3.frac (455559140305923833992073595352513226716578320405693494916570632819092312776361868873499492322584701562429262571222852381009652105979400) (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28672766708794480200845007806688319856945290910640759468992762699209611923801773975678176662481740988836865800588057482346114298618114189632453904638188208374317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3306147325 : Int) * (1705557740716246083103661276209445545883204909540200272071116419385355469889116931573001770471501410007476806640625 : Int) * (28672766708794480200845007806688319856945290910640759468992762699209611923801773975678176662481740988836865800588057482346114298618114189632453904638188208374317 : Int) = (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * 2202329402877 * 13019290697993670185176304091447942794501839502691544334716318843235150296687791831733890290246017977056053504347620092769960429951549496938035700721 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) = N3.frac (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125) (28672766708794480200845007806688319856945290910640759468992762699209611923801773975678176662481740988836865800588057482346114298618114189632453904638188208374317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2202329402877 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3306147325 : Int) * (3306147325 : Int) * (4850254798776563375877129 : Int) = (10930610134604655625 : Int) * 2202329402877 * 2202329402877 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) = N3.frac (10930610134604655625) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082F00LogY ^ 2) = (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogY) := pow_two q11EdgeS005G030082F00LogY
  have hBridge38 : (q11EdgeS005G030082F00LogY ^ 2) = N3.frac (10930610134604655625) (4850254798776563375877129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4850254798776563375877129 - (10930610134604655625 : Int) * 1) * (4850254798776563375877129 : Int) = (4850243868166428771221504 : Int) * 1 * 4850254798776563375877129 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2)) = N3.frac (4850243868166428771221504) (4850254798776563375877129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28672766708794480200845007806688319856945290910640759468992762699209611923801773975678176662481740988836865800588057482346114298618114189632453904638188208374317 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4850254798776563375877129 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (28672702091398616099187804768238577794486232458755839815557542941804312915242427405321528577658407497380506079696451790042416703997476203299033597741031533576192 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4850243868166428771221504 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * 4850254798776563375877129 * (28672702091398616099187804768238577794486232458755839815557542941804312915242427405321528577658407497380506079696451790042416703997476203299033597741031533576192 : Int) = (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * 28672766708794480200845007806688319856945290910640759468992762699209611923801773975678176662481740988836865800588057482346114298618114189632453904638188208374317 * (4850243868166428771221504 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))) = N3.frac (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125) (28672702091398616099187804768238577794486232458755839815557542941804312915242427405321528577658407497380506079696451790042416703997476203299033597741031533576192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (28672702091398616099187804768238577794486232458755839815557542941804312915242427405321528577658407497380506079696451790042416703997476203299033597741031533576192 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * (14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 : Int) = (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * 1 * 28672702091398616099187804768238577794486232458755839815557542941804312915242427405321528577658407497380506079696451790042416703997476203299033597741031533576192 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2)))) = N3.frac (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125) (14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G030082F00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G030082F00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G030082F00LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G030082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((551408887551 : Int) * 1099511627776 - (1102817775101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082F00LogUp - q11EdgeS005G030082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1102817775101 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1102817775101 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1102817775101 : Int) = (1 : Int) * 1099511627776 * (1102817775101 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082F00LogUp - q11EdgeS005G030082F00LogDown) / q11EdgeS005G030082F00LogDown) = N3.frac (1) (1102817775101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((455559140305923833992073595352513226716578320405693494916570632819092312776361868873499492322584701562429262571222852381009652105979400 : Int) * 14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 - (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * 151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107) * (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) = (473479912897709328821773833426101243989700673356926939420609450094142521886335099919567804593545313364341107202121161466585950998048272659988027682552532215825 : Int) * 151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 * 14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) = N3.frac (473479912897709328821773833426101243989700673356926939420609450094142521886335099919567804593545313364341107202121161466585950998048272659988027682552532215825) (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((473479912897709328821773833426101243989700673356926939420609450094142521886335099919567804593545313364341107202121161466585950998048272659988027682552532215825 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056) * (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 : Int) = (-51896922331994714709892040024280067836271680462065797209202950580898011068272755309081794030221804510475005014224805867225378041359027220191983690559842761562864047588142094779 : Int) * 157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogK : Rat) * L2.hi)) = N3.frac (-51896922331994714709892040024280067836271680462065797209202950580898011068272755309081794030221804510475005014224805867225378041359027220191983690559842761562864047588142094779) (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((455559140305923833992073595352513226716578320405693494916570632819092312776361868873499492322584701562429262571222852381009652105979400 : Int) * 14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 + (5638825162102060571694897426045944531254922674103200109472193759714471130948021989932287845664618375429947674274444580078125 : Int) * 151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107) * (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) = (473479912897709328821773833426101368043854239602259516708352823104922209494633930189970212981808027082705988058604939976918555619652532118836861720333293934575 : Int) * 151731068996902665536213385215132345383155727250312302945495053889537560052606313150289032383741618568236917688503501576378361172273272107 * 14336351045699308049593902384119288897243116229377919907778771470902156457621213702660764288829203748690253039848225895021208351998738101649516798870515766788096 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) = N3.frac (473479912897709328821773833426101368043854239602259516708352823104922209494633930189970212981808027082705988058604939976918555619652532118836861720333293934575) (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1102817775101 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((473479912897709328821773833426101368043854239602259516708352823104922209494633930189970212981808027082705988058604939976918555619652532118836861720333293934575 : Int) * 1102817775101 + (1 : Int) * 157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056) * (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) = (473479913040706535670611276814063032375142379904689967063228218090031214730270172546540944035952274386529751923769865603864337625126435447456365411189305858031 : Int) * 157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 * 1102817775101 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogUp - q11EdgeS005G030082F00LogDown) / q11EdgeS005G030082F00LogDown)) = N3.frac (473479913040706535670611276814063032375142379904689967063228218090031214730270172546540944035952274386529751923769865603864337625126435447456365411189305858031) (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((473479913040706535670611276814063032375142379904689967063228218090031214730270172546540944035952274386529751923769865603864337625126435447456365411189305858031 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056) * (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 : Int) = (-51896922331926528328072058780721825907727171226315086147004171929413022945413991824695875956340540628910169917913823189111025257171038630126646686088720547836653126878734444101 : Int) * 157699861502692388545532926225312177869674278523157118985566486179923721033833350729268407177121241235592783438330484845233291871986119118144684787575673434669056 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogUp - q11EdgeS005G030082F00LogDown) / q11EdgeS005G030082F00LogDown)) + ((q11EdgeS005G030082F00LogK : Rat) * L2.lo)) = N3.frac (-51896922331926528328072058780721825907727171226315086147004171929413022945413991824695875956340540628910169917913823189111025257171038630126646686088720547836653126878734444101) (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-758822198185 : Int) * 75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 ≤ (-51896922331994714709892040024280067836271680462065797209202950580898011068272755309081794030221804510475005014224805867225378041359027220191983690559842761562864047588142094779 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-51896922331994714709892040024280067836271680462065797209202950580898011068272755309081794030221804510475005014224805867225378041359027220191983690559842761562864047588142094779 : Int) * 1099511627776 < ((-758822198185 : Int)+1) * 75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogK : Rat) * L2.hi))) = N3.frac (-758822198185) 1099511627776 := root129_rdn_cert (-758822198185 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-758822198183 : Int)-1) * 75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 < (-51896922331926528328072058780721825907727171226315086147004171929413022945413991824695875956340540628910169917913823189111025257171038630126646686088720547836653126878734444101 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-51896922331926528328072058780721825907727171226315086147004171929413022945413991824695875956340540628910169917913823189111025257171038630126646686088720547836653126878734444101 : Int) * 1099511627776 ≤ (-758822198183 : Int) * 75197153807970232270018065560012902197682513486460265629561656084024296299854922642358974064407940500065223426022760794273992477410373267242758172786556928000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogUp - q11EdgeS005G030082F00LogDown) / q11EdgeS005G030082F00LogDown)) + ((q11EdgeS005G030082F00LogK : Rat) * L2.lo))) = N3.frac (-758822198183) 1099511627776 := root129_rup_cert (-758822198183 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082F00LogPositive.lo = N3.frac (-758822198185) (1099511627776) := by simp only [q11EdgeS005G030082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082F00LogPositive.hi = N3.frac (-758822198183) (1099511627776) := by simp only [q11EdgeS005G030082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-758822198185 : Int) * 1099511627776 = (-758822198185 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogK : Rat) * L2.hi))) = q11EdgeS005G030082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-758822198183 : Int) * 1099511627776 = (-758822198183 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F00LogY * q11EdgeS005G030082F00LogP6) / ((1 : Rat) - (q11EdgeS005G030082F00LogY ^ 2))))) + ((q11EdgeS005G030082F00LogUp - q11EdgeS005G030082F00LogDown) / q11EdgeS005G030082F00LogDown)) + ((q11EdgeS005G030082F00LogK : Rat) * L2.lo))) = q11EdgeS005G030082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082F00LogValue : QI := ⟨((-758822198185 : Rat) / 1099511627776), ((-758822198183 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082F00LogValue_exact : logI q11EdgeS005G030082F00LogArgument = q11EdgeS005G030082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082F00LogArgument q11EdgeS005G030082F00LogK q11EdgeS005G030082F00LogPositive q11EdgeS005G030082F00LogValue q11EdgeS005G030082F00LogK_exact q11EdgeS005G030082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F00LogArgument = N3.frac (274921755195943644293237137765316816433274521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (274921755195943644293237137765316816433274521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F00LogPositive.lo = N3.frac (-758822198185) (1099511627776) := by simp only [q11EdgeS005G030082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082F00LogPositive.hi = N3.frac (-758822198183) (1099511627776) := by simp only [q11EdgeS005G030082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082F00LogValue.lo = N3.frac (-758822198185) (1099511627776) := by simp only [q11EdgeS005G030082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082F00LogValue.hi = N3.frac (-758822198183) (1099511627776) := by simp only [q11EdgeS005G030082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-758822198185 : Int) * 1099511627776 = (-758822198185 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F00LogPositive.lo = q11EdgeS005G030082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-758822198183 : Int) * 1099511627776 = (-758822198183 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082F00LogPositive.hi = q11EdgeS005G030082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082F00AtanMagnitude : Rat := ((3795271936910241790487 : Rat) / 4017806940775000000000)
def q11EdgeS005G030082F00AtanReduced : Rat := ((3795271936910241790487 : Rat) / 4017806940775000000000)
def q11EdgeS005G030082F00AtanRatio : Rat := ((3127666925315967161948 : Rat) / 27457043573830725371461)
def q11EdgeS005G030082F00AtanDown : Rat := ((31311693691 : Rat) / 274877906944)
def q11EdgeS005G030082F00AtanUp : Rat := ((125246774765 : Rat) / 1099511627776)
def q11EdgeS005G030082F00AtanIndex : Nat := 3
theorem q11EdgeS005G030082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082F00AtanArgument = q11EdgeS005G030082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082F00AtanArgument = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4017806940775000000000 ≤ (3795271936910241790487 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G030082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082F00AtanMagnitude = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3795271936910241790487 : Int) * 4017806940775000000000 = (3795271936910241790487 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F00AtanArgument = q11EdgeS005G030082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082F00AtanMagnitude = q11EdgeS005G030082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G030082F00AtanMagnitude = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3795271936910241790487 : Int) * 1 ≤ (1 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082F00AtanReduced = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3795271936910241790487 : Int) * 4017806940775000000000 = (3795271936910241790487 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F00AtanMagnitude = q11EdgeS005G030082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082F00AtanIndex_exact : atIdx q11EdgeS005G030082F00AtanReduced = q11EdgeS005G030082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G030082F00AtanReduced = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4017806940775000000000 ≤ (3795271936910241790487 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4017806940775000000000 ≤ (3795271936910241790487 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4017806940775000000000 ≤ (3795271936910241790487 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G030082F00AtanIndex]
theorem q11EdgeS005G030082F00AtanRatio_exact : (q11EdgeS005G030082F00AtanReduced - (q11EdgeS005G030082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082F00AtanReduced * ((q11EdgeS005G030082F00AtanIndex : Rat) / 4)) = q11EdgeS005G030082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G030082F00AtanReduced = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G030082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G030082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3795271936910241790487 : Int) * 4 - (3 : Int) * 4017806940775000000000) * (4017806940775000000000 : Int) = (781916731328991790487 : Int) * 4017806940775000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082F00AtanReduced - ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (781916731328991790487) (4017806940775000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3795271936910241790487 : Int) * (3 : Int) * (16071227763100000000000 : Int) = (11385815810730725371461 : Int) * 4017806940775000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F00AtanReduced * ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (11385815810730725371461) (16071227763100000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 16071227763100000000000 + (11385815810730725371461 : Int) * 1) * (16071227763100000000000 : Int) = (27457043573830725371461 : Int) * 1 * 16071227763100000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082F00AtanReduced * ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27457043573830725371461) (16071227763100000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27457043573830725371461 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27457043573830725371461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (781916731328991790487 : Int) * 16071227763100000000000 * (27457043573830725371461 : Int) = (3127666925315967161948 : Int) * 4017806940775000000000 * (27457043573830725371461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082F00AtanReduced - ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F00AtanReduced * ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3127666925315967161948) (27457043573830725371461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082F00AtanRatio = N3.frac (3127666925315967161948) (27457043573830725371461) := by simp only [q11EdgeS005G030082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (27457043573830725371461 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (27457043573830725371461 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3127666925315967161948 : Int) * 27457043573830725371461 = (3127666925315967161948 : Int) * 27457043573830725371461 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082F00AtanReduced - ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F00AtanReduced * ((q11EdgeS005G030082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082F00AtanDown_exact : rdn q11EdgeS005G030082F00AtanRatio = q11EdgeS005G030082F00AtanDown := by
  have hBridge1 : q11EdgeS005G030082F00AtanRatio = N3.frac (3127666925315967161948) (27457043573830725371461) := by simp only [q11EdgeS005G030082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (27457043573830725371461 : Nat) := by decide +kernel
  have hInt3 : (125246774764 : Int) * 27457043573830725371461 ≤ (3127666925315967161948 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3127666925315967161948 : Int) * 1099511627776 < ((125246774764 : Int)+1) * 27457043573830725371461 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082F00AtanRatio) = N3.frac (125246774764) 1099511627776 := root129_rdn_cert (125246774764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125246774764 : Int) * 274877906944 = (31311693691 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082F00AtanRatio) = q11EdgeS005G030082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082F00AtanUp_exact : rup q11EdgeS005G030082F00AtanRatio = q11EdgeS005G030082F00AtanUp := by
  have hBridge1 : q11EdgeS005G030082F00AtanRatio = N3.frac (3127666925315967161948) (27457043573830725371461) := by simp only [q11EdgeS005G030082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (27457043573830725371461 : Nat) := by decide +kernel
  have hInt3 : ((125246774765 : Int)-1) * 27457043573830725371461 < (3127666925315967161948 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3127666925315967161948 : Int) * 1099511627776 ≤ (125246774765 : Int) * 27457043573830725371461 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082F00AtanRatio) = N3.frac (125246774765) 1099511627776 := root129_rup_cert (125246774765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F00AtanUp = N3.frac (125246774765) (1099511627776) := by simp only [q11EdgeS005G030082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125246774765 : Int) * 1099511627776 = (125246774765 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082F00AtanRatio) = q11EdgeS005G030082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082F00AtanH0 : Rat := ((8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G030082F00AtanH1 : Rat := ((37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G030082F00AtanH2 : Rat := ((296188929252822146886072982541092025858946358121671388173435952734621933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G030082F00AtanH3 : Rat := ((559546591136006110070870921295966118807268900815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G030082F00AtanH4 : Rat := ((822312701528866474779167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G030082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F00AtanP1 : Rat := ((980422161799009203481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G030082F00AtanP2 : Rat := ((961227615346642581509877192129342062517361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G030082F00AtanP3 : Rat := ((942408856619061795160594380311866330058862575337707318344133641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G030082F00AtanP4 : Rat := ((923958528504993068884525783982600337550958408067494748001892324996868921344426404321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G030082F00AtanP5 : Rat := ((905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G030082F00AtanP6 : Rat := ((888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G030082F00AtanH6_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 6 0 = q11EdgeS005G030082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082F00AtanH5_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 5 1 = q11EdgeS005G030082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-980422161799009203481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH6)) = q11EdgeS005G030082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F00AtanDown ^ 2) 5 0 q11EdgeS005G030082F00AtanH6 q11EdgeS005G030082F00AtanH5 q11EdgeS005G030082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_baca5b1416282f6f : q11EdgeS005G030082F00AtanH4 = N3.frac (822312701528866474779167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanH4_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 4 2 = q11EdgeS005G030082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH4 = N3.frac (822312701528866474779167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_baca5b1416282f6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-980422161799009203481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-980422161799009203481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH5) = N3.frac (-980422161799009203481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-980422161799009203481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822312701528866474779167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH5)) = N3.frac (822312701528866474779167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822312701528866474779167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822312701528866474779167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH5)) = q11EdgeS005G030082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F00AtanDown ^ 2) 4 1 q11EdgeS005G030082F00AtanH5 q11EdgeS005G030082F00AtanH4 q11EdgeS005G030082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9abf20bdf9c0af1 : q11EdgeS005G030082F00AtanH3 = N3.frac (559546591136006110070870921295966118807268900815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanH3_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 3 3 = q11EdgeS005G030082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH3 = N3.frac (559546591136006110070870921295966118807268900815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d9abf20bdf9c0af1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F00AtanH4 = N3.frac (822312701528866474779167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_baca5b1416282f6f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-980422161799009203481 : Int) * (822312701528866474779167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-806213596507714689744331800861993600042680327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH4) = N3.frac (-806213596507714689744331800861993600042680327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-806213596507714689744331800861993600042680327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559546591136006110070870921295966118807268900815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH4)) = N3.frac (559546591136006110070870921295966118807268900815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559546591136006110070870921295966118807268900815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559546591136006110070870921295966118807268900815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH4)) = q11EdgeS005G030082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F00AtanDown ^ 2) 3 2 q11EdgeS005G030082F00AtanH4 q11EdgeS005G030082F00AtanH3 q11EdgeS005G030082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_30fb04370044e736 : q11EdgeS005G030082F00AtanH2 = N3.frac (296188929252822146886072982541092025858946358121671388173435952734621933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanH2_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 2 4 = q11EdgeS005G030082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH2 = N3.frac (296188929252822146886072982541092025858946358121671388173435952734621933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_30fb04370044e736
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F00AtanH3 = N3.frac (559546591136006110070870921295966118807268900815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d9abf20bdf9c0af1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-980422161799009203481 : Int) * (559546591136006110070870921295966118807268900815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-548591878508829431438976148756327810068459847091695899408175541737015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH3) = N3.frac (-548591878508829431438976148756327810068459847091695899408175541737015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-548591878508829431438976148756327810068459847091695899408175541737015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296188929252822146886072982541092025858946358121671388173435952734621933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH3)) = N3.frac (296188929252822146886072982541092025858946358121671388173435952734621933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296188929252822146886072982541092025858946358121671388173435952734621933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296188929252822146886072982541092025858946358121671388173435952734621933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH3)) = q11EdgeS005G030082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F00AtanDown ^ 2) 2 3 q11EdgeS005G030082F00AtanH3 q11EdgeS005G030082F00AtanH2 q11EdgeS005G030082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3457f749d5b03ba : q11EdgeS005G030082F00AtanH1 = N3.frac (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanH1_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 1 5 = q11EdgeS005G030082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH1 = N3.frac (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e3457f749d5b03ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F00AtanH2 = N3.frac (296188929252822146886072982541092025858946358121671388173435952734621933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_30fb04370044e736
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-980422161799009203481 : Int) * (296188929252822146886072982541092025858946358121671388173435952734621933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-290390190318985685040890778401450273524688028546206347785572350724056519147315847458002548773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH2) = N3.frac (-290390190318985685040890778401450273524688028546206347785572350724056519147315847458002548773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-290390190318985685040890778401450273524688028546206347785572350724056519147315847458002548773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH2)) = N3.frac (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH2)) = q11EdgeS005G030082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F00AtanDown ^ 2) 1 4 q11EdgeS005G030082F00AtanH2 q11EdgeS005G030082F00AtanH1 q11EdgeS005G030082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_99b4eeb8844d4bbf : q11EdgeS005G030082F00AtanH0 = N3.frac (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanH0_exact : hsum (-q11EdgeS005G030082F00AtanDown ^ 2) 0 6 = q11EdgeS005G030082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge8 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (-980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F00AtanH0 = N3.frac (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_99b4eeb8844d4bbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F00AtanH1 = N3.frac (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e3457f749d5b03ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-980422161799009203481 : Int) * (37354034652342317189199985543403858142706447886400295563970303153344909900479146482811180959707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-36622723405764555804752603295925305120661533673524655243182014488318420547470278790560841202959675223163443225140067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH1) = N3.frac (-36622723405764555804752603295925305120661533673524655243182014488318420547470278790560841202959675223163443225140067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-36622723405764555804752603295925305120661533673524655243182014488318420547470278790560841202959675223163443225140067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH1)) = N3.frac (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F00AtanDown ^ 2)) * q11EdgeS005G030082F00AtanH1)) = q11EdgeS005G030082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F00AtanDown ^ 2) 0 5 q11EdgeS005G030082F00AtanH1 q11EdgeS005G030082F00AtanH0 q11EdgeS005G030082F00AtanH1_exact hBridge33
theorem q11EdgeS005G030082F00AtanP0_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1f98eb75ad143bc : q11EdgeS005G030082F00AtanP1 = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanP1_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP1 = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1f98eb75ad143bc
  have hBridge2 : q11EdgeS005G030082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge10 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (980422161799009203481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F00AtanP0 * (q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (980422161799009203481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (980422161799009203481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F00AtanP0 * (q11EdgeS005G030082F00AtanDown ^ 2)) = q11EdgeS005G030082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00AtanDown ^ 2) 0 q11EdgeS005G030082F00AtanP0 q11EdgeS005G030082F00AtanP1 q11EdgeS005G030082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4166043f2838a1d8 : q11EdgeS005G030082F00AtanP2 = N3.frac (961227615346642581509877192129342062517361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanP2_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP2 = N3.frac (961227615346642581509877192129342062517361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4166043f2838a1d8
  have hBridge2 : q11EdgeS005G030082F00AtanP1 = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1f98eb75ad143bc
  have hBridge3 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge10 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (980422161799009203481 : Int) * (980422161799009203481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (961227615346642581509877192129342062517361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F00AtanP1 * (q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (961227615346642581509877192129342062517361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (961227615346642581509877192129342062517361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (961227615346642581509877192129342062517361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F00AtanP1 * (q11EdgeS005G030082F00AtanDown ^ 2)) = q11EdgeS005G030082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00AtanDown ^ 2) 1 q11EdgeS005G030082F00AtanP1 q11EdgeS005G030082F00AtanP2 q11EdgeS005G030082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4720cd1bd13cb6f9 : q11EdgeS005G030082F00AtanP3 = N3.frac (942408856619061795160594380311866330058862575337707318344133641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanP3_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP3 = N3.frac (942408856619061795160594380311866330058862575337707318344133641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4720cd1bd13cb6f9
  have hBridge2 : q11EdgeS005G030082F00AtanP2 = N3.frac (961227615346642581509877192129342062517361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4166043f2838a1d8
  have hBridge3 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge10 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (961227615346642581509877192129342062517361 : Int) * (980422161799009203481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (942408856619061795160594380311866330058862575337707318344133641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F00AtanP2 * (q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (942408856619061795160594380311866330058862575337707318344133641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (942408856619061795160594380311866330058862575337707318344133641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (942408856619061795160594380311866330058862575337707318344133641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F00AtanP2 * (q11EdgeS005G030082F00AtanDown ^ 2)) = q11EdgeS005G030082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00AtanDown ^ 2) 2 q11EdgeS005G030082F00AtanP2 q11EdgeS005G030082F00AtanP3 q11EdgeS005G030082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3886334d7cb6655b : q11EdgeS005G030082F00AtanP4 = N3.frac (923958528504993068884525783982600337550958408067494748001892324996868921344426404321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanP4_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP4 = N3.frac (923958528504993068884525783982600337550958408067494748001892324996868921344426404321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3886334d7cb6655b
  have hBridge2 : q11EdgeS005G030082F00AtanP3 = N3.frac (942408856619061795160594380311866330058862575337707318344133641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4720cd1bd13cb6f9
  have hBridge3 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge10 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (942408856619061795160594380311866330058862575337707318344133641 : Int) * (980422161799009203481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (923958528504993068884525783982600337550958408067494748001892324996868921344426404321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F00AtanP3 * (q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (923958528504993068884525783982600337550958408067494748001892324996868921344426404321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (923958528504993068884525783982600337550958408067494748001892324996868921344426404321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (923958528504993068884525783982600337550958408067494748001892324996868921344426404321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F00AtanP3 * (q11EdgeS005G030082F00AtanDown ^ 2)) = q11EdgeS005G030082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00AtanDown ^ 2) 3 q11EdgeS005G030082F00AtanP3 q11EdgeS005G030082F00AtanP4 q11EdgeS005G030082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29d45a789e1d3819 : q11EdgeS005G030082F00AtanP5 = N3.frac (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanP5_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP5 = N3.frac (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29d45a789e1d3819
  have hBridge2 : q11EdgeS005G030082F00AtanP4 = N3.frac (923958528504993068884525783982600337550958408067494748001892324996868921344426404321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3886334d7cb6655b
  have hBridge3 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge10 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (923958528504993068884525783982600337550958408067494748001892324996868921344426404321 : Int) * (980422161799009203481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F00AtanP4 * (q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F00AtanP4 * (q11EdgeS005G030082F00AtanDown ^ 2)) = q11EdgeS005G030082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00AtanDown ^ 2) 4 q11EdgeS005G030082F00AtanP4 q11EdgeS005G030082F00AtanP5 q11EdgeS005G030082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d4ae0bb54224afc : q11EdgeS005G030082F00AtanP6 = N3.frac (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanP6_exact : (q11EdgeS005G030082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G030082F00AtanP6 = N3.frac (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6d4ae0bb54224afc
  have hBridge2 : q11EdgeS005G030082F00AtanP5 = N3.frac (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29d45a789e1d3819
  have hBridge3 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31311693691 : Int) * (31311693691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (980422161799009203481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F00AtanDown ^ 2) = (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanDown) := pow_two q11EdgeS005G030082F00AtanDown
  have hBridge10 : (q11EdgeS005G030082F00AtanDown ^ 2) = N3.frac (980422161799009203481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (905869417929496771796039974293290921167384653728406046570334448450887348974716983292228338656347066641401 : Int) * (980422161799009203481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F00AtanP5 * (q11EdgeS005G030082F00AtanDown ^ 2)) = N3.frac (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F00AtanP5 * (q11EdgeS005G030082F00AtanDown ^ 2)) = q11EdgeS005G030082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F00AtanDown ^ 2) 5 q11EdgeS005G030082F00AtanP5 q11EdgeS005G030082F00AtanP6 q11EdgeS005G030082F00AtanP5_exact hBridge19
def q11EdgeS005G030082F00AtanSeries : QI := ⟨((261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309 : Rat) / (45045 * 2 ^ 494)), ((261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G030082F00AtanShifted : QI := ⟨((166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G030082F00AtanPositive : QI := ⟨((166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G030082F00AtanValue : QI := ⟨((832246180415 : Rat) / 1099511627776), ((832246180417 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fa47ffb782275da : q11EdgeS005G030082F00AtanSeries.lo = N3.frac (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5226f8bb14104d4c : q11EdgeS005G030082F00AtanSeries.hi = N3.frac (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanSeries_exact : atser q11EdgeS005G030082F00AtanRatio = q11EdgeS005G030082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082F00AtanRatio q11EdgeS005G030082F00AtanDown q11EdgeS005G030082F00AtanUp q11EdgeS005G030082F00AtanH0 q11EdgeS005G030082F00AtanP6 q11EdgeS005G030082F00AtanSeries
    q11EdgeS005G030082F00AtanDown_exact q11EdgeS005G030082F00AtanUp_exact q11EdgeS005G030082F00AtanH0_exact q11EdgeS005G030082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F00AtanDown = N3.frac (31311693691) (274877906944) := by simp only [q11EdgeS005G030082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F00AtanUp = N3.frac (125246774765) (1099511627776) := by simp only [q11EdgeS005G030082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F00AtanH0 = N3.frac (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_99b4eeb8844d4bbf
  have hBridge7 : q11EdgeS005G030082F00AtanP6 = N3.frac (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6d4ae0bb54224afc
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (31311693691 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31311693691 : Int) * (8496374243500914848604427018391426059541919502086648638784370275868645700592394394243841194620554868239021930925679773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (266035867796602493217775457626436756317051711223516377518358304676324203127953150516828649049206331006759119274576245138130412143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanH0) = N3.frac (266035867796602493217775457626436756317051711223516377518358304676324203127953150516828649049206331006759119274576245138130412143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31311693691 : Int) * (888134453034047372724441678686927458382725999730801338115430650616869196549872114174715701118622177369957171989797638867916881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) = N3.frac (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) / (13 : Rat)) = N3.frac (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((266035867796602493217775457626436756317051711223516377518358304676324203127953150516828649049206331006759119274576245138130412143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanH0) - ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) / (13 : Rat))) = N3.frac (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((266035867796602493217775457626436756317051711223516377518358304676324203127953150516828649049206331006759119274576245138130412143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (27808993949825916928731025992038915662817066749152599957043287732668248479782869644261277290434603673767570955133148645307249385120097771 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (261314323987450008486442870937640521281710993664813741795219297477654920112823596106637777874593551641598106211324581891656427327660278019378725107366339 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanH0) + ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) / (13 : Rat))) = N3.frac (261314323987450008486442870937640521281710993664813741795219297477654920112823596106637777874593551641598106211324581891656427327660278019378725107366339) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((125246774765 : Int) * 274877906944 - (31311693691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082F00AtanUp - q11EdgeS005G030082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((261314323987450008486442870937640521281710993664813741795219297477654920112823596106637777874593551641598106211324581891656427327660278019378725107366339 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanH0) + ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F00AtanUp - q11EdgeS005G030082F00AtanDown)) = N3.frac (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082F00AtanSeries.lo = N3.frac (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fa47ffb782275da
  have hBridge52 : q11EdgeS005G030082F00AtanSeries.hi = N3.frac (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5226f8bb14104d4c
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanH0) - ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) / (13 : Rat))) = q11EdgeS005G030082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanH0) + ((q11EdgeS005G030082F00AtanDown * q11EdgeS005G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F00AtanUp - q11EdgeS005G030082F00AtanDown)) = q11EdgeS005G030082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ac0750a6ea942348 : q11EdgeS005G030082F00AtanShifted.lo = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddcf40a4ffe46164 : q11EdgeS005G030082F00AtanShifted.hi = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanShifted_exact : atanS q11EdgeS005G030082F00AtanReduced = q11EdgeS005G030082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082F00AtanReduced q11EdgeS005G030082F00AtanRatio q11EdgeS005G030082F00AtanIndex q11EdgeS005G030082F00AtanSeries q11EdgeS005G030082F00AtanShifted
    q11EdgeS005G030082F00AtanIndex_exact q11EdgeS005G030082F00AtanRatio_exact q11EdgeS005G030082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F00AtanSeries.lo = N3.frac (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fa47ffb782275da
  have hBridge9 : q11EdgeS005G030082F00AtanSeries.hi = N3.frac (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5226f8bb14104d4c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (261314323987257292158370577333324415271586163979270419522647669959952610128836205144672882587958820989975394407865372624937354607548298781139842829813309 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G030082F00AtanSeries.lo) = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (261314323989545397307940190130267355900995164176811167401117552967279222578237477497554130479792161297879800919208392949944699966701306251721825726855619 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G030082F00AtanSeries.hi) = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082F00AtanShifted.lo = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac0750a6ea942348
  have hBridge21 : q11EdgeS005G030082F00AtanShifted.hi = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddcf40a4ffe46164
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G030082F00AtanSeries.lo) = q11EdgeS005G030082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G030082F00AtanSeries.hi) = q11EdgeS005G030082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cdf2f177549d32ec : q11EdgeS005G030082F00AtanPositive.lo = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f87ad8ef6136cb5a : q11EdgeS005G030082F00AtanPositive.hi = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F00AtanPositive_exact : atanP q11EdgeS005G030082F00AtanMagnitude = q11EdgeS005G030082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082F00AtanMagnitude q11EdgeS005G030082F00AtanReduced q11EdgeS005G030082F00AtanShifted q11EdgeS005G030082F00AtanPositive
    q11EdgeS005G030082F00AtanReduced_exact q11EdgeS005G030082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F00AtanMagnitude = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3795271936910241790487 : Int) * 1 ≤ (1 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F00AtanShifted.lo = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac0750a6ea942348
  have hBridge10 : q11EdgeS005G030082F00AtanShifted.hi = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddcf40a4ffe46164
  have hBridge11 : q11EdgeS005G030082F00AtanPositive.lo = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cdf2f177549d32ec
  have hBridge12 : q11EdgeS005G030082F00AtanPositive.hi = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f87ad8ef6136cb5a
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G030082F00AtanShifted.lo = q11EdgeS005G030082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G030082F00AtanShifted.hi = q11EdgeS005G030082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G030082F00AtanValue_exact : atanI q11EdgeS005G030082F00AtanArgument = q11EdgeS005G030082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082F00AtanArgument q11EdgeS005G030082F00AtanMagnitude q11EdgeS005G030082F00AtanPositive q11EdgeS005G030082F00AtanValue
    q11EdgeS005G030082F00AtanMagnitude_exact q11EdgeS005G030082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F00AtanArgument = N3.frac (3795271936910241790487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4017806940775000000000 ≤ (3795271936910241790487 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G030082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F00AtanPositive.lo = N3.frac (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cdf2f177549d32ec
  have hBridge10 : q11EdgeS005G030082F00AtanPositive.hi = N3.frac (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f87ad8ef6136cb5a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (832246180415 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121476734249319307938479950175063189328871765504234103927799151063884327885286871471402422774897990031751784716051370589628222261600047287957244889487047090407898873856 rfl
  have hInt13 : (166309294049891532100744206925265093053394474248211510024878459957924227566237537582212981779780684092119164451848021691347154800206458774241469065954022693412741361581 : Int) * 1099511627776 < ((832246180415 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98240708639717989034307623599988648549949489708802810901030107133498281450863663463471309119625440969645721709517006485880299714139860230201881638512952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS005G030082F00AtanPositive.lo) = N3.frac (832246180415) 1099511627776 := root129_rdn_cert (832246180415 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((832246180417 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141684506133374525064122182282453312981372170557564006883454634320663704511595819773097524978507826338527432282092204266846202097440407055207496714781888578199522115583 rfl
  have hInt17 : (166309294050109742812402066457706336449821092559819656257295195776061326489866994773233664549699695603073364061060261751854410285372052430417584782548207997354240331859 : Int) * 1099511627776 ≤ (832246180417 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78032936755662771908665391492598524897449084655472907945374623876718904824554715161776206916015604662870074143476172808662319878299500462951629813218111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS005G030082F00AtanPositive.hi) = N3.frac (832246180417) 1099511627776 := root129_rup_cert (832246180417 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G030082F00AtanValue.lo = N3.frac (832246180415) (1099511627776) := by simp only [q11EdgeS005G030082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G030082F00AtanValue.hi = N3.frac (832246180417) (1099511627776) := by simp only [q11EdgeS005G030082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (832246180415 : Int) * 1099511627776 = (832246180415 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G030082F00AtanPositive.lo) = q11EdgeS005G030082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (832246180417 : Int) * 1099511627776 = (832246180417 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G030082F00AtanPositive.hi) = q11EdgeS005G030082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G030082F00 : EV := ⟨⟨((-72685723885 : Rat) / 274877906944), ((-145371447769 : Rat) / 549755813888)⟩, ⟨((-758822198185 : Rat) / 2199023255552), ((-758822198183 : Rat) / 2199023255552)⟩, ⟨((832246180415 : Rat) / 1099511627776), ((832246180417 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082F00AtU_exact : edge q11EdgeS005G030082F00U q11EdgeS005G030082Y = q11EdgeS005G030082F00 := by
  refine q11Edge082_exact q11EdgeS005G030082F00U q11EdgeS005G030082Y q11EdgeS005G030082F00LogArgument q11EdgeS005G030082F00AtanArgument q11EdgeS005G030082F00LogValue q11EdgeS005G030082F00AtanValue q11EdgeS005G030082F00
    q11EdgeS005G030082F00LogArgument_exact q11EdgeS005G030082F00AtanArgument_exact q11EdgeS005G030082F00LogValue_exact q11EdgeS005G030082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F00U = N3.frac (11385815810730725371461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23413567211923171445000 ≤ (11385815810730725371461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G030082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082F00LogValue.lo = N3.frac (-758822198185) (1099511627776) := by simp only [q11EdgeS005G030082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082F00LogValue.hi = N3.frac (-758822198183) (1099511627776) := by simp only [q11EdgeS005G030082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-758822198185 : Int) * (2199023255552 : Int) = (-758822198185 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) = N3.frac (-758822198185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-758822198183 : Int) * (2199023255552 : Int) = (-758822198183 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) = N3.frac (-758822198183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082F00AtanValue.lo = N3.frac (832246180415) (1099511627776) := by simp only [q11EdgeS005G030082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082F00AtanValue.hi = N3.frac (832246180417) (1099511627776) := by simp only [q11EdgeS005G030082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-758822198185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2957845453737 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) - (1 : Rat)) = N3.frac (-2957845453737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11385815810730725371461 : Int) * (-2957845453737 : Int) * (51486978794448856381888544112640000 : Int) = (-33677483532856730899876199415599757 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) - (1 : Rat))) = N3.frac (-33677483532856730899876199415599757) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (832246180415 : Int) * (80448404366326338096700850176 : Int) = (31348167000983155030515234375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.lo) = N3.frac (31348167000983155030515234375) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-33677483532856730899876199415599757 : Int) * 80448404366326338096700850176 + (31348167000983155030515234375 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (-13614656652227511680346449415599757 : Int) * 51486978794448856381888544112640000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.lo)) = N3.frac (-13614656652227511680346449415599757) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-758822198183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2957845453735 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) - (1 : Rat)) = N3.frac (-2957845453735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11385815810730725371461 : Int) * (-2957845453735 : Int) * (10297395758889771276377708822528000 : Int) = (-6735496706566791853650947592971367 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) - (1 : Rat))) = N3.frac (-6735496706566791853650947592971367) (10297395758889771276377708822528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (832246180417 : Int) * (80448404366326338096700850176 : Int) = (31348167001058488910654765625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.hi) = N3.frac (31348167001058488910654765625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-6735496706566791853650947592971367 : Int) * 80448404366326338096700850176 + (31348167001058488910654765625 : Int) * 10297395758889771276377708822528000) * (10297395758889771276377708822528000 : Int) = (-2722931330431305273087137592971367 : Int) * 10297395758889771276377708822528000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.hi)) = N3.frac (-2722931330431305273087137592971367) (10297395758889771276377708822528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt79 : (-290742895540 : Int) * 51486978794448856381888544112640000 ≤ (-13614656652227511680346449415599757 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-13614656652227511680346449415599757 : Int) * 1099511627776 < ((-290742895540 : Int)+1) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.lo))) = N3.frac (-290742895540) 1099511627776 := root129_rdn_cert (-290742895540 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10297395758889771276377708822528000 : Nat) := by decide +kernel
  have hInt83 : ((-290742895538 : Int)-1) * 10297395758889771276377708822528000 < (-2722931330431305273087137592971367 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2722931330431305273087137592971367 : Int) * 1099511627776 ≤ (-290742895538 : Int) * 10297395758889771276377708822528000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.hi))) = N3.frac (-290742895538) 1099511627776 := root129_rup_cert (-290742895538 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082F00.g.lo = N3.frac (-72685723885) (274877906944) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-290742895540 : Int) * 274877906944 = (-72685723885 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.lo))) = q11EdgeS005G030082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082F00.g.hi = N3.frac (-145371447769) (549755813888) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-290742895538 : Int) * 549755813888 = (-145371447769 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F00AtanValue.hi))) = q11EdgeS005G030082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082F00.l.lo = N3.frac (-758822198185) (2199023255552) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-758822198185 : Int) * 2199023255552 = (-758822198185 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.lo) = q11EdgeS005G030082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082F00.l.hi = N3.frac (-758822198183) (2199023255552) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-758822198183 : Int) * 2199023255552 = (-758822198183 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F00LogValue.hi) = q11EdgeS005G030082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082F00.a.lo = N3.frac (832246180415) (1099511627776) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (832246180415 : Int) * 1099511627776 = (832246180415 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082F00AtanValue.lo = q11EdgeS005G030082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082F00.a.hi = N3.frac (832246180417) (1099511627776) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (832246180417 : Int) * 1099511627776 = (832246180417 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082F00AtanValue.hi = q11EdgeS005G030082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082F00_exact : edge (q11EdgeS005G030082X + frequencyEdge 0) q11EdgeS005G030082Y = q11EdgeS005G030082F00 := by
  rw [q11EdgeS005G030082F00U_exact]
  exact q11EdgeS005G030082F00AtU_exact

end Li2Lean.P0.Q11Data
end
