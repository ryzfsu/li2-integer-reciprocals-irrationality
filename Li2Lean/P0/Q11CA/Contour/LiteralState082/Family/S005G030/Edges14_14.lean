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

def q11EdgeS005G030082E0U : Rat := ((-320967795230860351039 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082E0LogArgument : Rat := ((145387973845633238719110749079691850308379521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082E0AtanArgument : Rat := ((-320967795230860351039 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082E0U_exact : q11EdgeS005G030082X = q11EdgeS005G030082E0U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0U = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-320967795230860351039 : Int) * 23413567211923171445000 = (-320967795230860351039 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082X = q11EdgeS005G030082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G030082E0LogArgument_exact : q11EdgeS005G030082E0U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082E0LogArgument := by
  have hBridge1 : q11EdgeS005G030082E0U = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-320967795230860351039 : Int) * (-320967795230860351039 : Int) * (548195129587243791871419225306863388025000000 : Int) = (103020325575359500705124079691850308379521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0U * q11EdgeS005G030082E0U) = N3.frac (103020325575359500705124079691850308379521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0U ^ 2) = (q11EdgeS005G030082E0U * q11EdgeS005G030082E0U) := pow_two q11EdgeS005G030082E0U
  have hBridge8 : (q11EdgeS005G030082E0U ^ 2) = N3.frac (103020325575359500705124079691850308379521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((103020325575359500705124079691850308379521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (145387973845633238719110749079691850308379521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082E0U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (145387973845633238719110749079691850308379521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082E0LogArgument = N3.frac (145387973845633238719110749079691850308379521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (145387973845633238719110749079691850308379521 : Int) * 548195129587243791871419225306863388025000000 = (145387973845633238719110749079691850308379521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082E0U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082E0AtanArgument_exact : q11EdgeS005G030082E0U / q11EdgeS005G030082Y = q11EdgeS005G030082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G030082E0U = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-320967795230860351039 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (-320967795230860351039 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0U / q11EdgeS005G030082Y) = N3.frac (-320967795230860351039) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082E0AtanArgument = N3.frac (-320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-320967795230860351039 : Int) * 12053420822325000000000 = (-320967795230860351039 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082E0U / q11EdgeS005G030082Y) = q11EdgeS005G030082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082E0LogK : Int := -2
def q11EdgeS005G030082E0LogDown : Rat := ((291603772369 : Rat) / 274877906944)
def q11EdgeS005G030082E0LogUp : Rat := ((1166415089477 : Rat) / 1099511627776)
def q11EdgeS005G030082E0LogY : Rat := ((16725865425 : Rat) / 566481679313)
theorem q11EdgeS005G030082E0LogK_exact : logRed q11EdgeS005G030082E0LogArgument = q11EdgeS005G030082E0LogK := by
  have hBridge1 : q11EdgeS005G030082E0LogArgument = N3.frac (145387973845633238719110749079691850308379521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-130100095751781219406761720796491918398397119 : Int) * 145387973845633238719110749079691850308379521 + (34504117781411405054874956403506565623365149 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082E0LogArgument.num = (145387973845633238719110749079691850308379521 : Int) ∧ q11EdgeS005G030082E0LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-130100095751781219406761720796491918398397119) (34504117781411405054874956403506565623365149) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145387973845633238719110749079691850308379521 := by decide +kernel
  have hInt6 : (145387973845633238719110749079691850308379521 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 145387973845633238719110749079691850308379521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (145387973845633238719110749079691850308379521 : Int) * 4 * (137048782396810947967854806326715847006250000 : Int) = (145387973845633238719110749079691850308379521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082E0LogArgument / pow2z (-2 : Int)) = N3.frac (145387973845633238719110749079691850308379521) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (137048782396810947967854806326715847006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (145387973845633238719110749079691850308379521 : Int) * 3 ≤ (4 : Int) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082E0LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (137048782396810947967854806326715847006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 137048782396810947967854806326715847006250000 ≤ (145387973845633238719110749079691850308379521 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082E0LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (146 : Int) - 148 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082E0LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145387973845633238719110749079691850308379521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G030082E0LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G030082E0LogDown_exact : rdn (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK) = q11EdgeS005G030082E0LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G030082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G030082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G030082E0LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G030082E0LogArgument = N3.frac (145387973845633238719110749079691850308379521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (145387973845633238719110749079691850308379521 : Int) * 4 * (137048782396810947967854806326715847006250000 : Int) = (145387973845633238719110749079691850308379521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK) = N3.frac (145387973845633238719110749079691850308379521) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (137048782396810947967854806326715847006250000 : Nat) := by decide +kernel
  have hInt18 : (1166415089476 : Int) * 137048782396810947967854806326715847006250000 ≤ (145387973845633238719110749079691850308379521 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (145387973845633238719110749079691850308379521 : Int) * 1099511627776 < ((1166415089476 : Int)+1) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK)) = N3.frac (1166415089476) 1099511627776 := root129_rdn_cert (1166415089476 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082E0LogDown = N3.frac (291603772369) (274877906944) := by simp only [q11EdgeS005G030082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1166415089476 : Int) * 274877906944 = (291603772369 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK)) = q11EdgeS005G030082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G030082E0LogUp_exact : rup (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK) = q11EdgeS005G030082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G030082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G030082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G030082E0LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G030082E0LogArgument = N3.frac (145387973845633238719110749079691850308379521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (145387973845633238719110749079691850308379521 : Int) * 4 * (137048782396810947967854806326715847006250000 : Int) = (145387973845633238719110749079691850308379521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK) = N3.frac (145387973845633238719110749079691850308379521) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (137048782396810947967854806326715847006250000 : Nat) := by decide +kernel
  have hInt25 : ((1166415089477 : Int)-1) * 137048782396810947967854806326715847006250000 < (145387973845633238719110749079691850308379521 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (145387973845633238719110749079691850308379521 : Int) * 1099511627776 ≤ (1166415089477 : Int) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK)) = N3.frac (1166415089477) 1099511627776 := root129_rup_cert (1166415089477 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G030082E0LogUp = N3.frac (1166415089477) (1099511627776) := by simp only [q11EdgeS005G030082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1166415089477 : Int) * 1099511627776 = (1166415089477 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G030082E0LogArgument / pow2z q11EdgeS005G030082E0LogK)) = q11EdgeS005G030082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G030082E0LogY_exact : logCoordinate q11EdgeS005G030082E0LogDown = q11EdgeS005G030082E0LogY := by
  have hBridge1 : q11EdgeS005G030082E0LogDown = N3.frac (291603772369) (274877906944) := by simp only [q11EdgeS005G030082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((291603772369 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (16725865425 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082E0LogDown - (1 : Rat)) = N3.frac (16725865425) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((291603772369 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (566481679313 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082E0LogDown + (1 : Rat)) = N3.frac (566481679313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16725865425 : Int) * 274877906944 * (566481679313 : Int) = (16725865425 : Int) * 274877906944 * (566481679313 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082E0LogDown - (1 : Rat)) / (q11EdgeS005G030082E0LogDown + (1 : Rat))) = N3.frac (16725865425) (566481679313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082E0LogDown = ((q11EdgeS005G030082E0LogDown - (1 : Rat)) / (q11EdgeS005G030082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082E0LogDown = N3.frac (16725865425) (566481679313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16725865425 : Int) * 566481679313 = (16725865425 : Int) * 566481679313 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082E0LogDown = q11EdgeS005G030082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082E0LogH0 : Rat := ((262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748 : Rat) / 262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373)
def q11EdgeS005G030082E0LogH1 : Rat := ((816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117 : Rat) / 2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351)
def q11EdgeS005G030082E0LogH2 : Rat := ((2546105949090782905664802510011750853206583473708583350459670131194959968 : Rat) / 12722602031923068375577695647793998409184978284351526036200076644241690465)
def q11EdgeS005G030082E0LogH3 : Rat := ((1133524061665207691717339673151093347554416814071 : Rat) / 7929288152006848155373888661978162168799554425997)
def q11EdgeS005G030082E0LogH4 : Rat := ((3532434214137979187547284 : Rat) / 31769247806730380643044931)
def q11EdgeS005G030082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082E0LogP1 : Rat := ((279754574215210430625 : Rat) / 320901492997276572151969)
def q11EdgeS005G030082E0LogP2 : Rat := ((78262621794333680726022386949797937890625 : Rat) / 102977768207881144874985567038677430763630576961)
def q11EdgeS005G030082E0LogP3 : Rat := ((21894326437039867003560465189592422039526649938928410400390625 : Rat) / 33045719563436541235266741942322073790090852686627340353766432842186209)
def q11EdgeS005G030082E0LogP4 : Rat := ((6125037970122913235357386150485233382973496530675314572578861883783545074462890625 : Rat) / 10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521)
def q11EdgeS005G030082E0LogP5 : Rat := ((1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625 : Rat) / 3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849)
def q11EdgeS005G030082E0LogP6 : Rat := ((479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625 : Rat) / 1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681)
theorem q11EdgeS005G030082E0LogH6_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 6 0 = q11EdgeS005G030082E0LogH6 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082E0LogH5_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 5 1 = q11EdgeS005G030082E0LogH5 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (279754574215210430625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 320901492997276572151969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH6)) = q11EdgeS005G030082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 5 0 q11EdgeS005G030082E0LogH6 q11EdgeS005G030082E0LogH5 q11EdgeS005G030082E0LogH6_exact hBridge32
theorem q11EdgeS005G030082E0LogH4_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 4 2 = q11EdgeS005G030082E0LogH4 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH4 = N3.frac (3532434214137979187547284) (31769247806730380643044931) := by simp only [q11EdgeS005G030082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3529916422970042293671659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (279754574215210430625 : Int) * (1 : Int) * (3529916422970042293671659 : Int) = (279754574215210430625 : Int) * 320901492997276572151969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH5) = N3.frac (279754574215210430625) (3529916422970042293671659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3529916422970042293671659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31769247806730380643044931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3529916422970042293671659 + (279754574215210430625 : Int) * 9) * (31769247806730380643044931 : Int) = (3532434214137979187547284 : Int) * 9 * 3529916422970042293671659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH5)) = N3.frac (3532434214137979187547284) (31769247806730380643044931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31769247806730380643044931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31769247806730380643044931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3532434214137979187547284 : Int) * 31769247806730380643044931 = (3532434214137979187547284 : Int) * 31769247806730380643044931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH5)) = q11EdgeS005G030082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 4 1 q11EdgeS005G030082E0LogH5 q11EdgeS005G030082E0LogH4 q11EdgeS005G030082E0LogH5_exact hBridge32
theorem q11EdgeS005G030082E0LogH3_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 3 3 = q11EdgeS005G030082E0LogH3 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH3 = N3.frac (1133524061665207691717339673151093347554416814071) (7929288152006848155373888661978162168799554425997) := by simp only [q11EdgeS005G030082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E0LogH4 = N3.frac (3532434214137979187547284) (31769247806730380643044931) := by simp only [q11EdgeS005G030082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31769247806730380643044931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1132755450286692593624841237425451738399936346571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (279754574215210430625 : Int) * (3532434214137979187547284 : Int) * (1132755450286692593624841237425451738399936346571 : Int) = (109801625502156870356919389377372736354352500 : Int) * 320901492997276572151969 * 31769247806730380643044931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH4) = N3.frac (109801625502156870356919389377372736354352500) (1132755450286692593624841237425451738399936346571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1132755450286692593624841237425451738399936346571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7929288152006848155373888661978162168799554425997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1132755450286692593624841237425451738399936346571 + (109801625502156870356919389377372736354352500 : Int) * 7) * (7929288152006848155373888661978162168799554425997 : Int) = (1133524061665207691717339673151093347554416814071 : Int) * 7 * 1132755450286692593624841237425451738399936346571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH4)) = N3.frac (1133524061665207691717339673151093347554416814071) (7929288152006848155373888661978162168799554425997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7929288152006848155373888661978162168799554425997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7929288152006848155373888661978162168799554425997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1133524061665207691717339673151093347554416814071 : Int) * 7929288152006848155373888661978162168799554425997 = (1133524061665207691717339673151093347554416814071 : Int) * 7929288152006848155373888661978162168799554425997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH4)) = q11EdgeS005G030082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 3 2 q11EdgeS005G030082E0LogH4 q11EdgeS005G030082E0LogH3 q11EdgeS005G030082E0LogH4_exact hBridge32
theorem q11EdgeS005G030082E0LogH2_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 2 4 = q11EdgeS005G030082E0LogH2 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH2 = N3.frac (2546105949090782905664802510011750853206583473708583350459670131194959968) (12722602031923068375577695647793998409184978284351526036200076644241690465) := by simp only [q11EdgeS005G030082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E0LogH3 = N3.frac (1133524061665207691717339673151093347554416814071) (7929288152006848155373888661978162168799554425997) := by simp only [q11EdgeS005G030082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7929288152006848155373888661978162168799554425997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2544520406384613675115539129558799681836995656870305207240015328848338093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (279754574215210430625 : Int) * (1133524061665207691717339673151093347554416814071 : Int) * (2544520406384613675115539129558799681836995656870305207240015328848338093 : Int) = (317108541233846109852676090590234273917563367655628643930960469324375 : Int) * 320901492997276572151969 * 7929288152006848155373888661978162168799554425997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH3) = N3.frac (317108541233846109852676090590234273917563367655628643930960469324375) (2544520406384613675115539129558799681836995656870305207240015328848338093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2544520406384613675115539129558799681836995656870305207240015328848338093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12722602031923068375577695647793998409184978284351526036200076644241690465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2544520406384613675115539129558799681836995656870305207240015328848338093 + (317108541233846109852676090590234273917563367655628643930960469324375 : Int) * 5) * (12722602031923068375577695647793998409184978284351526036200076644241690465 : Int) = (2546105949090782905664802510011750853206583473708583350459670131194959968 : Int) * 5 * 2544520406384613675115539129558799681836995656870305207240015328848338093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH3)) = N3.frac (2546105949090782905664802510011750853206583473708583350459670131194959968) (12722602031923068375577695647793998409184978284351526036200076644241690465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12722602031923068375577695647793998409184978284351526036200076644241690465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12722602031923068375577695647793998409184978284351526036200076644241690465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2546105949090782905664802510011750853206583473708583350459670131194959968 : Int) * 12722602031923068375577695647793998409184978284351526036200076644241690465 = (2546105949090782905664802510011750853206583473708583350459670131194959968 : Int) * 12722602031923068375577695647793998409184978284351526036200076644241690465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH3)) = q11EdgeS005G030082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 2 3 q11EdgeS005G030082E0LogH3 q11EdgeS005G030082E0LogH2 q11EdgeS005G030082E0LogH3_exact hBridge32
theorem q11EdgeS005G030082E0LogH1_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 1 5 = q11EdgeS005G030082E0LogH1 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH1 = N3.frac (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117) (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351) := by simp only [q11EdgeS005G030082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E0LogH2 = N3.frac (2546105949090782905664802510011750853206583473708583350459670131194959968) (12722602031923068375577695647793998409184978284351526036200076644241690465) := by simp only [q11EdgeS005G030082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12722602031923068375577695647793998409184978284351526036200076644241690465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (816540397370859442838162440161210042282514192204211911810282739779297816184515966793810287655117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (279754574215210430625 : Int) * (2546105949090782905664802510011750853206583473708583350459670131194959968 : Int) * (816540397370859442838162440161210042282514192204211911810282739779297816184515966793810287655117 : Int) = (142456957138941243364288145865795799003630813722316985362634062068820207484962242508583244000 : Int) * 320901492997276572151969 * 12722602031923068375577695647793998409184978284351526036200076644241690465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH2) = N3.frac (142456957138941243364288145865795799003630813722316985362634062068820207484962242508583244000) (816540397370859442838162440161210042282514192204211911810282739779297816184515966793810287655117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (816540397370859442838162440161210042282514192204211911810282739779297816184515966793810287655117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 816540397370859442838162440161210042282514192204211911810282739779297816184515966793810287655117 + (142456957138941243364288145865795799003630813722316985362634062068820207484962242508583244000 : Int) * 3) * (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 : Int) = (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117 : Int) * 3 * 816540397370859442838162440161210042282514192204211911810282739779297816184515966793810287655117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH2)) = N3.frac (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117) (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117 : Int) * 2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 = (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117 : Int) * 2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH2)) = q11EdgeS005G030082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 1 4 q11EdgeS005G030082E0LogH2 q11EdgeS005G030082E0LogH1 q11EdgeS005G030082E0LogH2_exact hBridge32
theorem q11EdgeS005G030082E0LogH0_exact : hsum (q11EdgeS005G030082E0LogY ^ 2) 0 6 = q11EdgeS005G030082E0LogH0 := by
  have hBridge1 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge8 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082E0LogH0 = N3.frac (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748) (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373) := by simp only [q11EdgeS005G030082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082E0LogH1 = N3.frac (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117) (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351) := by simp only [q11EdgeS005G030082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (279754574215210430625 : Int) * (816967768242276266568255304598807429679525084645378862766370641965504276806970853521336037387117 : Int) * (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) = (76183490050722903651426059773217042818560128793353968011277346980463192093022027721395053479410505218190183132419375 : Int) * 320901492997276572151969 * 2449621192112578328514487320483630126847542576612635735430848219337893448553547900381430862965351 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH1) = N3.frac (76183490050722903651426059773217042818560128793353968011277346980463192093022027721395053479410505218190183132419375) (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 + (76183490050722903651426059773217042818560128793353968011277346980463192093022027721395053479410505218190183132419375 : Int) * 1) * (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) = (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748 : Int) * 1 * 262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH1)) = N3.frac (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748) (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748 : Int) * 262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 = (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748 : Int) * 262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082E0LogY ^ 2) * q11EdgeS005G030082E0LogH1)) = q11EdgeS005G030082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 0 5 q11EdgeS005G030082E0LogH1 q11EdgeS005G030082E0LogH0 q11EdgeS005G030082E0LogH1_exact hBridge32
theorem q11EdgeS005G030082E0LogP0_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082E0LogP0 := by
  have hBridge1 : q11EdgeS005G030082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082E0LogP1_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082E0LogP1 := by
  have hBridge1 : q11EdgeS005G030082E0LogP1 = N3.frac (279754574215210430625) (320901492997276572151969) := by simp only [q11EdgeS005G030082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge10 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (279754574215210430625 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 1 * 320901492997276572151969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E0LogP0 * (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (279754574215210430625 : Int) * 320901492997276572151969 = (279754574215210430625 : Int) * 320901492997276572151969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E0LogP0 * (q11EdgeS005G030082E0LogY ^ 2)) = q11EdgeS005G030082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 0 q11EdgeS005G030082E0LogP0 q11EdgeS005G030082E0LogP1 q11EdgeS005G030082E0LogP0_exact hBridge19
theorem q11EdgeS005G030082E0LogP2_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082E0LogP2 := by
  have hBridge1 : q11EdgeS005G030082E0LogP2 = N3.frac (78262621794333680726022386949797937890625) (102977768207881144874985567038677430763630576961) := by simp only [q11EdgeS005G030082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0LogP1 = N3.frac (279754574215210430625) (320901492997276572151969) := by simp only [q11EdgeS005G030082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge10 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge9.trans hBridge8
  have hInt11 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (102977768207881144874985567038677430763630576961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (279754574215210430625 : Int) * (279754574215210430625 : Int) * (102977768207881144874985567038677430763630576961 : Int) = (78262621794333680726022386949797937890625 : Int) * 320901492997276572151969 * 320901492997276572151969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E0LogP1 * (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (78262621794333680726022386949797937890625) (102977768207881144874985567038677430763630576961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102977768207881144874985567038677430763630576961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (102977768207881144874985567038677430763630576961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78262621794333680726022386949797937890625 : Int) * 102977768207881144874985567038677430763630576961 = (78262621794333680726022386949797937890625 : Int) * 102977768207881144874985567038677430763630576961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E0LogP1 * (q11EdgeS005G030082E0LogY ^ 2)) = q11EdgeS005G030082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 1 q11EdgeS005G030082E0LogP1 q11EdgeS005G030082E0LogP2 q11EdgeS005G030082E0LogP1_exact hBridge19
theorem q11EdgeS005G030082E0LogP3_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082E0LogP3 := by
  have hBridge1 : q11EdgeS005G030082E0LogP3 = N3.frac (21894326437039867003560465189592422039526649938928410400390625) (33045719563436541235266741942322073790090852686627340353766432842186209) := by simp only [q11EdgeS005G030082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0LogP2 = N3.frac (78262621794333680726022386949797937890625) (102977768207881144874985567038677430763630576961) := by simp only [q11EdgeS005G030082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge10 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge9.trans hBridge8
  have hInt11 : (102977768207881144874985567038677430763630576961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33045719563436541235266741942322073790090852686627340353766432842186209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78262621794333680726022386949797937890625 : Int) * (279754574215210430625 : Int) * (33045719563436541235266741942322073790090852686627340353766432842186209 : Int) = (21894326437039867003560465189592422039526649938928410400390625 : Int) * 102977768207881144874985567038677430763630576961 * 320901492997276572151969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E0LogP2 * (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (21894326437039867003560465189592422039526649938928410400390625) (33045719563436541235266741942322073790090852686627340353766432842186209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33045719563436541235266741942322073790090852686627340353766432842186209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33045719563436541235266741942322073790090852686627340353766432842186209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21894326437039867003560465189592422039526649938928410400390625 : Int) * 33045719563436541235266741942322073790090852686627340353766432842186209 = (21894326437039867003560465189592422039526649938928410400390625 : Int) * 33045719563436541235266741942322073790090852686627340353766432842186209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E0LogP2 * (q11EdgeS005G030082E0LogY ^ 2)) = q11EdgeS005G030082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 2 q11EdgeS005G030082E0LogP2 q11EdgeS005G030082E0LogP3 q11EdgeS005G030082E0LogP2_exact hBridge19
theorem q11EdgeS005G030082E0LogP4_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082E0LogP4 := by
  have hBridge1 : q11EdgeS005G030082E0LogP4 = N3.frac (6125037970122913235357386150485233382973496530675314572578861883783545074462890625) (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521) := by simp only [q11EdgeS005G030082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0LogP3 = N3.frac (21894326437039867003560465189592422039526649938928410400390625) (33045719563436541235266741942322073790090852686627340353766432842186209) := by simp only [q11EdgeS005G030082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge10 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge9.trans hBridge8
  have hInt11 : (33045719563436541235266741942322073790090852686627340353766432842186209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21894326437039867003560465189592422039526649938928410400390625 : Int) * (279754574215210430625 : Int) * (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 : Int) = (6125037970122913235357386150485233382973496530675314572578861883783545074462890625 : Int) * 33045719563436541235266741942322073790090852686627340353766432842186209 * 320901492997276572151969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E0LogP3 * (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (6125037970122913235357386150485233382973496530675314572578861883783545074462890625) (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6125037970122913235357386150485233382973496530675314572578861883783545074462890625 : Int) * 10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 = (6125037970122913235357386150485233382973496530675314572578861883783545074462890625 : Int) * 10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E0LogP3 * (q11EdgeS005G030082E0LogY ^ 2)) = q11EdgeS005G030082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 3 q11EdgeS005G030082E0LogP3 q11EdgeS005G030082E0LogP4 q11EdgeS005G030082E0LogP3_exact hBridge19
theorem q11EdgeS005G030082E0LogP5_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082E0LogP5 := by
  have hBridge1 : q11EdgeS005G030082E0LogP5 = N3.frac (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625) (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849) := by simp only [q11EdgeS005G030082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0LogP4 = N3.frac (6125037970122913235357386150485233382973496530675314572578861883783545074462890625) (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521) := by simp only [q11EdgeS005G030082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge10 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge9.trans hBridge8
  have hInt11 : (10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6125037970122913235357386150485233382973496530675314572578861883783545074462890625 : Int) * (279754574215210430625 : Int) * (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 : Int) = (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625 : Int) * 10604420745076096660235875846249481068604080418236518335198477139990880729669038529789743995521 * 320901492997276572151969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E0LogP4 * (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625) (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625 : Int) * 3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 = (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625 : Int) * 3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E0LogP4 * (q11EdgeS005G030082E0LogY ^ 2)) = q11EdgeS005G030082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 4 q11EdgeS005G030082E0LogP4 q11EdgeS005G030082E0LogP5 q11EdgeS005G030082E0LogP4_exact hBridge19
theorem q11EdgeS005G030082E0LogP6_exact : (q11EdgeS005G030082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082E0LogP6 := by
  have hBridge1 : q11EdgeS005G030082E0LogP6 = N3.frac (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625) (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681) := by simp only [q11EdgeS005G030082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082E0LogP5 = N3.frac (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625) (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849) := by simp only [q11EdgeS005G030082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge10 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge9.trans hBridge8
  have hInt11 : (3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1713507389383732378940995341843271407564667504282902291896369558924737843297619685369725131988525390625 : Int) * (279754574215210430625 : Int) * (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 : Int) = (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625 : Int) * 3402974449466211442112628403657373387865471116855144275876482217971836169217090148247486887592440106276383839267330849 * 320901492997276572151969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082E0LogP5 * (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625) (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625 : Int) * 1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 = (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625 : Int) * 1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082E0LogP5 * (q11EdgeS005G030082E0LogY ^ 2)) = q11EdgeS005G030082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0LogY ^ 2) 5 q11EdgeS005G030082E0LogP5 q11EdgeS005G030082E0LogP6 q11EdgeS005G030082E0LogP5_exact hBridge19
def q11EdgeS005G030082E0LogPositive : QI := ⟨((-91206238339 : Rat) / 68719476736), ((-729649906711 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082E0LogPositive_exact : logPos q11EdgeS005G030082E0LogArgument q11EdgeS005G030082E0LogK = q11EdgeS005G030082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082E0LogArgument q11EdgeS005G030082E0LogK q11EdgeS005G030082E0LogDown q11EdgeS005G030082E0LogUp q11EdgeS005G030082E0LogY q11EdgeS005G030082E0LogH0 q11EdgeS005G030082E0LogP6 q11EdgeS005G030082E0LogPositive
    q11EdgeS005G030082E0LogDown_exact q11EdgeS005G030082E0LogUp_exact q11EdgeS005G030082E0LogY_exact q11EdgeS005G030082E0LogH0_exact q11EdgeS005G030082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0LogDown = N3.frac (291603772369) (274877906944) := by simp only [q11EdgeS005G030082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082E0LogUp = N3.frac (1166415089477) (1099511627776) := by simp only [q11EdgeS005G030082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082E0LogY = N3.frac (16725865425) (566481679313) := by simp only [q11EdgeS005G030082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082E0LogH0 = N3.frac (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748) (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373) := by simp only [q11EdgeS005G030082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082E0LogP6 = N3.frac (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625) (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681) := by simp only [q11EdgeS005G030082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (291603772369 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (566481679313 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 566481679313 ≤ (16725865425 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16725865425 : Int) * (262105216098949003946323813141390967908459836126639463210500408130811848221808963442777885398097298688499745806716894748 : Int) * (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) = (4383936571661564523944006022075751826547392938071724919153068273303534769353502272602647599334647968919875743509854842628937287900 : Int) * 566481679313 * 262029032608898281042672387081617750865641275997846109242489130783831385029715941415056490344617888183281555623584475373 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0) = N3.frac (4383936571661564523944006022075751826547392938071724919153068273303534769353502272602647599334647968919875743509854842628937287900) (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4383936571661564523944006022075751826547392938071724919153068273303534769353502272602647599334647968919875743509854842628937287900 : Int) * (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) = (8767873143323129047888012044151503653094785876143449838306136546607069538707004545205295198669295937839751487019709685257874575800 : Int) * 1 * 148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) = N3.frac (8767873143323129047888012044151503653094785876143449838306136546607069538707004545205295198669295937839751487019709685257874575800) (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (618609086351138332634890265751923530650070878946738103306159490541235497868897585772706899404111109061918353077644969991343520838698948709351288237195153 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16725865425 : Int) * (479361530131662837349037321634996056373843455993048482284759952167375074063738493515935989322439251535615980625152587890625 : Int) * (618609086351138332634890265751923530650070878946738103306159490541235497868897585772706899404111109061918353077644969991343520838698948709351288237195153 : Int) = (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * 566481679313 * 1092019581465292549445811287703418555922795997331632954966860235627511342899911394036513285137827821636890475508737946593165184350186629791681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) = N3.frac (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625) (618609086351138332634890265751923530650070878946738103306159490541235497868897585772706899404111109061918353077644969991343520838698948709351288237195153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (566481679313 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (16725865425 : Int) * (16725865425 : Int) * (320901492997276572151969 : Int) = (279754574215210430625 : Int) * 566481679313 * 566481679313 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) = N3.frac (279754574215210430625) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082E0LogY ^ 2) = (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogY) := pow_two q11EdgeS005G030082E0LogY
  have hBridge38 : (q11EdgeS005G030082E0LogY ^ 2) = N3.frac (279754574215210430625) (320901492997276572151969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 320901492997276572151969 - (279754574215210430625 : Int) * 1) * (320901492997276572151969 : Int) = (320621738423061361721344 : Int) * 1 * 320901492997276572151969 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2)) = N3.frac (320621738423061361721344) (320901492997276572151969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (618609086351138332634890265751923530650070878946738103306159490541235497868897585772706899404111109061918353077644969991343520838698948709351288237195153 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (320901492997276572151969 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (618069797113368124560938434339231408586556833261339546249998926008785514462338247578071446724284690623044617420141550452953768482065154078162075703574528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (320621738423061361721344 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * 320901492997276572151969 * (618069797113368124560938434339231408586556833261339546249998926008785514462338247578071446724284690623044617420141550452953768482065154078162075703574528 : Int) = (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * 618609086351138332634890265751923530650070878946738103306159490541235497868897585772706899404111109061918353077644969991343520838698948709351288237195153 * (320621738423061361721344 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))) = N3.frac (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625) (618069797113368124560938434339231408586556833261339546249998926008785514462338247578071446724284690623044617420141550452953768482065154078162075703574528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (618069797113368124560938434339231408586556833261339546249998926008785514462338247578071446724284690623044617420141550452953768482065154078162075703574528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * (309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 : Int) = (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * 1 * 618069797113368124560938434339231408586556833261339546249998926008785514462338247578071446724284690623044617420141550452953768482065154078162075703574528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2)))) = N3.frac (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625) (309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G030082E0LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G030082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G030082E0LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G030082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1166415089477 : Int) * 274877906944 - (291603772369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082E0LogUp - q11EdgeS005G030082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1166415089476 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (291603772369 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1166415089476 : Int) = (1 : Int) * 1099511627776 * (291603772369 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082E0LogUp - q11EdgeS005G030082E0LogDown) / q11EdgeS005G030082E0LogDown) = N3.frac (1) (1166415089476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((8767873143323129047888012044151503653094785876143449838306136546607069538707004545205295198669295937839751487019709685257874575800 : Int) * 309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 - (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * 148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749) * (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) = (200797909248938077222263711516353229609250911769489611352993690837499930619966879513550865068330426409868649005001159358869090120986641865353133782729925 : Int) * 148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 * 309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) = N3.frac (200797909248938077222263711516353229609250911769489611352993690837499930619966879513550865068330426409868649005001159358869090120986641865353133782729925) (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((200797909248938077222263711516353229609250911769489611352993690837499930619966879513550865068330426409868649005001159358869090120986641865353133782729925 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904) * (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 : Int) = (-2151369476601283959715028293897427432083973299977280722428669459577546511634049338174946338104429059726319692728758371848724526033880775884511961873148280828401761257847 : Int) * 3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogK : Rat) * L2.hi)) = N3.frac (-2151369476601283959715028293897427432083973299977280722428669459577546511634049338174946338104429059726319692728758371848724526033880775884511961873148280828401761257847) (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((8767873143323129047888012044151503653094785876143449838306136546607069538707004545205295198669295937839751487019709685257874575800 : Int) * 309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 + (8017736442904275148973661994969385009314619134956638650195391488380952564289497914939780450321355853922437486415709555149078369140625 : Int) * 148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749) * (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) = (200797909248938077398653913260247282886671475658816081557915311806545980924265492257931821482699380538543818912070988145162714822132252078632857903823675 : Int) * 148434646421049535791852086447289190703118529459907983734628493138574486979868174900167926193179111389364994360747152517813132058749 * 309034898556684062280469217169615704293278416630669773124999463004392757231169123789035723362142345311522308710070775226476884241032577039081037851787264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) = N3.frac (200797909248938077398653913260247282886671475658816081557915311806545980924265492257931821482699380538543818912070988145162714822132252078632857903823675) (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1166415089476 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((200797909248938077398653913260247282886671475658816081557915311806545980924265492257931821482699380538543818912070988145162714822132252078632857903823675 : Int) * 1166415089476 + (1 : Int) * 3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904) * (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) = (200797909251852463464810398756119219684662204353326716205878362473103829247648065138565017467099057374693972336928879678815896290425424465520428672613179 : Int) * 3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 * 1166415089476 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogUp - q11EdgeS005G030082E0LogDown) / q11EdgeS005G030082E0LogDown)) = N3.frac (200797909251852463464810398756119219684662204353326716205878362473103829247648065138565017467099057374693972336928879678815896290425424465520428672613179) (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((200797909251852463464810398756119219684662204353326716205878362473103829247648065138565017467099057374693972336928879678815896290425424465520428672613179 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904) * (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 : Int) = (-2151369476599894272057984143064291331579297618213837419154831036420103162922829944534852156539213781249516814708521950303314228181812666536620256196503969545833886905993 : Int) * 3399383884123524685085161388865772747226062582937367504374994093048320329542860361679392956983565798426745395810778527491245726651358347429891416369659904 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogUp - q11EdgeS005G030082E0LogDown) / q11EdgeS005G030082E0LogDown)) + ((q11EdgeS005G030082E0LogK : Rat) * L2.lo)) = N3.frac (-2151369476599894272057984143064291331579297618213837419154831036420103162922829944534852156539213781249516814708521950303314228181812666536620256196503969545833886905993) (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1459299813424 : Int) * 1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 ≤ (-2151369476601283959715028293897427432083973299977280722428669459577546511634049338174946338104429059726319692728758371848724526033880775884511961873148280828401761257847 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-2151369476601283959715028293897427432083973299977280722428669459577546511634049338174946338104429059726319692728758371848724526033880775884511961873148280828401761257847 : Int) * 1099511627776 < ((-1459299813424 : Int)+1) * 1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogK : Rat) * L2.hi))) = N3.frac (-1459299813424) 1099511627776 := root129_rdn_cert (-1459299813424 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1459299813422 : Int)-1) * 1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 < (-2151369476599894272057984143064291331579297618213837419154831036420103162922829944534852156539213781249516814708521950303314228181812666536620256196503969545833886905993 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-2151369476599894272057984143064291331579297618213837419154831036420103162922829944534852156539213781249516814708521950303314228181812666536620256196503969545833886905993 : Int) * 1099511627776 ≤ (-1459299813422 : Int) * 1620952550946962683241444296296011327374488154858287574946877523922119297763281040992447355739386462415096948533429397340414870572737859454103191552000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogUp - q11EdgeS005G030082E0LogDown) / q11EdgeS005G030082E0LogDown)) + ((q11EdgeS005G030082E0LogK : Rat) * L2.lo))) = N3.frac (-1459299813422) 1099511627776 := root129_rup_cert (-1459299813422 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082E0LogPositive.lo = N3.frac (-91206238339) (68719476736) := by simp only [q11EdgeS005G030082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082E0LogPositive.hi = N3.frac (-729649906711) (549755813888) := by simp only [q11EdgeS005G030082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1459299813424 : Int) * 68719476736 = (-91206238339 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogK : Rat) * L2.hi))) = q11EdgeS005G030082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1459299813422 : Int) * 549755813888 = (-729649906711 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082E0LogY * q11EdgeS005G030082E0LogP6) / ((1 : Rat) - (q11EdgeS005G030082E0LogY ^ 2))))) + ((q11EdgeS005G030082E0LogUp - q11EdgeS005G030082E0LogDown) / q11EdgeS005G030082E0LogDown)) + ((q11EdgeS005G030082E0LogK : Rat) * L2.lo))) = q11EdgeS005G030082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082E0LogValue : QI := ⟨((-91206238339 : Rat) / 68719476736), ((-729649906711 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082E0LogValue_exact : logI q11EdgeS005G030082E0LogArgument = q11EdgeS005G030082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082E0LogArgument q11EdgeS005G030082E0LogK q11EdgeS005G030082E0LogPositive q11EdgeS005G030082E0LogValue q11EdgeS005G030082E0LogK_exact q11EdgeS005G030082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0LogArgument = N3.frac (145387973845633238719110749079691850308379521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (145387973845633238719110749079691850308379521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082E0LogPositive.lo = N3.frac (-91206238339) (68719476736) := by simp only [q11EdgeS005G030082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082E0LogPositive.hi = N3.frac (-729649906711) (549755813888) := by simp only [q11EdgeS005G030082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082E0LogValue.lo = N3.frac (-91206238339) (68719476736) := by simp only [q11EdgeS005G030082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082E0LogValue.hi = N3.frac (-729649906711) (549755813888) := by simp only [q11EdgeS005G030082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-91206238339 : Int) * 68719476736 = (-91206238339 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082E0LogPositive.lo = q11EdgeS005G030082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-729649906711 : Int) * 549755813888 = (-729649906711 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082E0LogPositive.hi = q11EdgeS005G030082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082E0AtanMagnitude : Rat := ((320967795230860351039 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082E0AtanReduced : Rat := ((320967795230860351039 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082E0AtanRatio : Rat := ((320967795230860351039 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082E0AtanDown : Rat := ((29278644477 : Rat) / 1099511627776)
def q11EdgeS005G030082E0AtanUp : Rat := ((14639322239 : Rat) / 549755813888)
def q11EdgeS005G030082E0AtanIndex : Nat := 0
theorem q11EdgeS005G030082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082E0AtanArgument = q11EdgeS005G030082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082E0AtanArgument = N3.frac (-320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-320967795230860351039 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082E0AtanArgument) = N3.frac (320967795230860351039) (12053420822325000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-320967795230860351039) (12053420822325000000000))
  have hBridge8 : q11EdgeS005G030082E0AtanMagnitude = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (320967795230860351039 : Int) * 12053420822325000000000 = (320967795230860351039 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082E0AtanArgument) = q11EdgeS005G030082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082E0AtanMagnitude = q11EdgeS005G030082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G030082E0AtanMagnitude = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (320967795230860351039 : Int) * 1 ≤ (1 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082E0AtanReduced = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (320967795230860351039 : Int) * 12053420822325000000000 = (320967795230860351039 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082E0AtanMagnitude = q11EdgeS005G030082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082E0AtanIndex_exact : atIdx q11EdgeS005G030082E0AtanReduced = q11EdgeS005G030082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G030082E0AtanReduced = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (320967795230860351039 : Int) * 8 < (1 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G030082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G030082E0AtanIndex]
theorem q11EdgeS005G030082E0AtanRatio_exact : (q11EdgeS005G030082E0AtanReduced - (q11EdgeS005G030082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082E0AtanReduced * ((q11EdgeS005G030082E0AtanIndex : Rat) / 4)) = q11EdgeS005G030082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G030082E0AtanReduced = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G030082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G030082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G030082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((320967795230860351039 : Int) * 1 - (0 : Int) * 12053420822325000000000) * (12053420822325000000000 : Int) = (320967795230860351039 : Int) * 12053420822325000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082E0AtanReduced - ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (320967795230860351039) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (320967795230860351039 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12053420822325000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082E0AtanReduced * ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082E0AtanReduced * ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (320967795230860351039 : Int) * 1 * (12053420822325000000000 : Int) = (320967795230860351039 : Int) * 12053420822325000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082E0AtanReduced - ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082E0AtanReduced * ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (320967795230860351039) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082E0AtanRatio = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (320967795230860351039 : Int) * 12053420822325000000000 = (320967795230860351039 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082E0AtanReduced - ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082E0AtanReduced * ((q11EdgeS005G030082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082E0AtanDown_exact : rdn q11EdgeS005G030082E0AtanRatio = q11EdgeS005G030082E0AtanDown := by
  have hBridge1 : q11EdgeS005G030082E0AtanRatio = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12053420822325000000000 : Nat) := by decide +kernel
  have hInt3 : (29278644477 : Int) * 12053420822325000000000 ≤ (320967795230860351039 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (320967795230860351039 : Int) * 1099511627776 < ((29278644477 : Int)+1) * 12053420822325000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082E0AtanRatio) = N3.frac (29278644477) 1099511627776 := root129_rdn_cert (29278644477 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29278644477 : Int) * 1099511627776 = (29278644477 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082E0AtanRatio) = q11EdgeS005G030082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082E0AtanUp_exact : rup q11EdgeS005G030082E0AtanRatio = q11EdgeS005G030082E0AtanUp := by
  have hBridge1 : q11EdgeS005G030082E0AtanRatio = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12053420822325000000000 : Nat) := by decide +kernel
  have hInt3 : ((29278644478 : Int)-1) * 12053420822325000000000 < (320967795230860351039 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (320967795230860351039 : Int) * 1099511627776 ≤ (29278644478 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082E0AtanRatio) = N3.frac (29278644478) 1099511627776 := root129_rup_cert (29278644478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082E0AtanUp = N3.frac (14639322239) (549755813888) := by simp only [q11EdgeS005G030082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29278644478 : Int) * 549755813888 = (14639322239 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082E0AtanRatio) = q11EdgeS005G030082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082E0AtanH0 : Rat := ((993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G030082E0AtanH1 : Rat := ((822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G030082E0AtanH2 : Rat := ((135978354876308765222923178233866204562395762260868476424239504421827011157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G030082E0AtanH3 : Rat := ((16067656704000173278557730678751618479753828691511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G030082E0AtanH4 : Rat := ((13290468864559225858336175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082E0AtanP1 : Rat := ((857239022410562603529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082E0AtanP2 : Rat := ((734858741543417053606509068692510843253841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082E0AtanP3 : Rat := ((629949589210535123725875224199845336338664312333862186789404889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082E0AtanP4 : Rat := ((540017370022774624997719621399301619625902742977713251024279652684521938860361253281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082E0AtanP5 : Rat := ((462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082E0AtanP6 : Rat := ((396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082E0AtanH6_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 6 0 = q11EdgeS005G030082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082E0AtanH5_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 5 1 = q11EdgeS005G030082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-857239022410562603529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH6)) = q11EdgeS005G030082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E0AtanDown ^ 2) 5 0 q11EdgeS005G030082E0AtanH6 q11EdgeS005G030082E0AtanH5 q11EdgeS005G030082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45cb8e32f191c703 : q11EdgeS005G030082E0AtanH4 = N3.frac (13290468864559225858336175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanH4_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 4 2 = q11EdgeS005G030082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH4 = N3.frac (13290468864559225858336175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45cb8e32f191c703
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-857239022410562603529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-857239022410562603529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH5) = N3.frac (-857239022410562603529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-857239022410562603529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290468864559225858336175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH5)) = N3.frac (13290468864559225858336175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290468864559225858336175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290468864559225858336175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH5)) = q11EdgeS005G030082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E0AtanDown ^ 2) 4 1 q11EdgeS005G030082E0AtanH5 q11EdgeS005G030082E0AtanH4 q11EdgeS005G030082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_620174b11c2d534e : q11EdgeS005G030082E0AtanH3 = N3.frac (16067656704000173278557730678751618479753828691511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanH3_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 3 3 = q11EdgeS005G030082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH3 = N3.frac (16067656704000173278557730678751618479753828691511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_620174b11c2d534e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E0AtanH4 = N3.frac (13290468864559225858336175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45cb8e32f191c703
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-857239022410562603529 : Int) * (13290468864559225858336175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1265900948536974526114640161070676637347040175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH4) = N3.frac (-1265900948536974526114640161070676637347040175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1265900948536974526114640161070676637347040175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067656704000173278557730678751618479753828691511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH4)) = N3.frac (16067656704000173278557730678751618479753828691511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067656704000173278557730678751618479753828691511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067656704000173278557730678751618479753828691511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH4)) = q11EdgeS005G030082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E0AtanDown ^ 2) 3 2 q11EdgeS005G030082E0AtanH4 q11EdgeS005G030082E0AtanH3 q11EdgeS005G030082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99d317e5e00d078f : q11EdgeS005G030082E0AtanH2 = N3.frac (135978354876308765222923178233866204562395762260868476424239504421827011157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanH2_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 2 4 = q11EdgeS005G030082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH2 = N3.frac (135978354876308765222923178233866204562395762260868476424239504421827011157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99d317e5e00d078f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E0AtanH3 = N3.frac (16067656704000173278557730678751618479753828691511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_620174b11c2d534e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-857239022410562603529 : Int) * (16067656704000173278557730678751618479753828691511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13773822325365630998145864667704231264099559710836670224834615540942319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH3) = N3.frac (-13773822325365630998145864667704231264099559710836670224834615540942319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13773822325365630998145864667704231264099559710836670224834615540942319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135978354876308765222923178233866204562395762260868476424239504421827011157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH3)) = N3.frac (135978354876308765222923178233866204562395762260868476424239504421827011157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135978354876308765222923178233866204562395762260868476424239504421827011157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135978354876308765222923178233866204562395762260868476424239504421827011157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH3)) = q11EdgeS005G030082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E0AtanDown ^ 2) 2 3 q11EdgeS005G030082E0AtanH3 q11EdgeS005G030082E0AtanH2 q11EdgeS005G030082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d54f8ddc100d2757 : q11EdgeS005G030082E0AtanH1 = N3.frac (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanH1_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 1 5 = q11EdgeS005G030082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH1 = N3.frac (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d54f8ddc100d2757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E0AtanH2 = N3.frac (135978354876308765222923178233866204562395762260868476424239504421827011157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99d317e5e00d078f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-857239022410562603529 : Int) * (135978354876308765222923178233866204562395762260868476424239504421827011157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-116565952003163484271333896701537704605575494202034303884043814821710989756687774009474450573053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH2) = N3.frac (-116565952003163484271333896701537704605575494202034303884043814821710989756687774009474450573053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-116565952003163484271333896701537704605575494202034303884043814821710989756687774009474450573053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH2)) = N3.frac (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH2)) = q11EdgeS005G030082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E0AtanDown ^ 2) 1 4 q11EdgeS005G030082E0AtanH2 q11EdgeS005G030082E0AtanH1 q11EdgeS005G030082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c905afe321560cd7 : q11EdgeS005G030082E0AtanH0 = N3.frac (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanH0_exact : hsum (-q11EdgeS005G030082E0AtanDown ^ 2) 0 6 = q11EdgeS005G030082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge8 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (-857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082E0AtanH0 = N3.frac (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c905afe321560cd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082E0AtanH1 = N3.frac (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d54f8ddc100d2757
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-857239022410562603529 : Int) * (822005310973540891269269355185172951008224514624705213517958887567089461456276548436811980118862601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-234885009731749567365546340881654207092514646512463872163505855006764258467604680698618575386473540511958079449596239643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH1) = N3.frac (-234885009731749567365546340881654207092514646512463872163505855006764258467604680698618575386473540511958079449596239643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-234885009731749567365546340881654207092514646512463872163505855006764258467604680698618575386473540511958079449596239643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH1)) = N3.frac (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082E0AtanDown ^ 2)) * q11EdgeS005G030082E0AtanH1)) = q11EdgeS005G030082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082E0AtanDown ^ 2) 0 5 q11EdgeS005G030082E0AtanH1 q11EdgeS005G030082E0AtanH0 q11EdgeS005G030082E0AtanH1_exact hBridge33
theorem q11EdgeS005G030082E0AtanP0_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8773c44a0cc5713f : q11EdgeS005G030082E0AtanP1 = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanP1_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP1 = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8773c44a0cc5713f
  have hBridge2 : q11EdgeS005G030082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge10 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (857239022410562603529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E0AtanP0 * (q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (857239022410562603529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (857239022410562603529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E0AtanP0 * (q11EdgeS005G030082E0AtanDown ^ 2)) = q11EdgeS005G030082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0AtanDown ^ 2) 0 q11EdgeS005G030082E0AtanP0 q11EdgeS005G030082E0AtanP1 q11EdgeS005G030082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2bfa47a6f2d7c75f : q11EdgeS005G030082E0AtanP2 = N3.frac (734858741543417053606509068692510843253841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanP2_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP2 = N3.frac (734858741543417053606509068692510843253841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bfa47a6f2d7c75f
  have hBridge2 : q11EdgeS005G030082E0AtanP1 = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8773c44a0cc5713f
  have hBridge3 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge10 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (857239022410562603529 : Int) * (857239022410562603529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (734858741543417053606509068692510843253841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E0AtanP1 * (q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (734858741543417053606509068692510843253841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (734858741543417053606509068692510843253841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (734858741543417053606509068692510843253841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E0AtanP1 * (q11EdgeS005G030082E0AtanDown ^ 2)) = q11EdgeS005G030082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0AtanDown ^ 2) 1 q11EdgeS005G030082E0AtanP1 q11EdgeS005G030082E0AtanP2 q11EdgeS005G030082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e025935965d64767 : q11EdgeS005G030082E0AtanP3 = N3.frac (629949589210535123725875224199845336338664312333862186789404889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanP3_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP3 = N3.frac (629949589210535123725875224199845336338664312333862186789404889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e025935965d64767
  have hBridge2 : q11EdgeS005G030082E0AtanP2 = N3.frac (734858741543417053606509068692510843253841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bfa47a6f2d7c75f
  have hBridge3 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge10 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (734858741543417053606509068692510843253841 : Int) * (857239022410562603529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (629949589210535123725875224199845336338664312333862186789404889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E0AtanP2 * (q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (629949589210535123725875224199845336338664312333862186789404889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629949589210535123725875224199845336338664312333862186789404889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (629949589210535123725875224199845336338664312333862186789404889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E0AtanP2 * (q11EdgeS005G030082E0AtanDown ^ 2)) = q11EdgeS005G030082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0AtanDown ^ 2) 2 q11EdgeS005G030082E0AtanP2 q11EdgeS005G030082E0AtanP3 q11EdgeS005G030082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_065b51a47b4958e7 : q11EdgeS005G030082E0AtanP4 = N3.frac (540017370022774624997719621399301619625902742977713251024279652684521938860361253281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanP4_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP4 = N3.frac (540017370022774624997719621399301619625902742977713251024279652684521938860361253281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_065b51a47b4958e7
  have hBridge2 : q11EdgeS005G030082E0AtanP3 = N3.frac (629949589210535123725875224199845336338664312333862186789404889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e025935965d64767
  have hBridge3 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge10 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629949589210535123725875224199845336338664312333862186789404889 : Int) * (857239022410562603529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (540017370022774624997719621399301619625902742977713251024279652684521938860361253281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E0AtanP3 * (q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (540017370022774624997719621399301619625902742977713251024279652684521938860361253281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540017370022774624997719621399301619625902742977713251024279652684521938860361253281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (540017370022774624997719621399301619625902742977713251024279652684521938860361253281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E0AtanP3 * (q11EdgeS005G030082E0AtanDown ^ 2)) = q11EdgeS005G030082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0AtanDown ^ 2) 3 q11EdgeS005G030082E0AtanP3 q11EdgeS005G030082E0AtanP4 q11EdgeS005G030082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c699744fafffeaf : q11EdgeS005G030082E0AtanP5 = N3.frac (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanP5_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP5 = N3.frac (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c699744fafffeaf
  have hBridge2 : q11EdgeS005G030082E0AtanP4 = N3.frac (540017370022774624997719621399301619625902742977713251024279652684521938860361253281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_065b51a47b4958e7
  have hBridge3 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge10 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540017370022774624997719621399301619625902742977713251024279652684521938860361253281 : Int) * (857239022410562603529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E0AtanP4 * (q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E0AtanP4 * (q11EdgeS005G030082E0AtanDown ^ 2)) = q11EdgeS005G030082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0AtanDown ^ 2) 4 q11EdgeS005G030082E0AtanP4 q11EdgeS005G030082E0AtanP5 q11EdgeS005G030082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ce550495f3e889d : q11EdgeS005G030082E0AtanP6 = N3.frac (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanP6_exact : (q11EdgeS005G030082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G030082E0AtanP6 = N3.frac (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ce550495f3e889d
  have hBridge2 : q11EdgeS005G030082E0AtanP5 = N3.frac (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c699744fafffeaf
  have hBridge3 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29278644477 : Int) * (29278644477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (857239022410562603529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082E0AtanDown ^ 2) = (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanDown) := pow_two q11EdgeS005G030082E0AtanDown
  have hBridge10 : (q11EdgeS005G030082E0AtanDown ^ 2) = N3.frac (857239022410562603529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (462923962363046374646895628542008005340790328313289348268366462085110241604137076628527606506520753428649 : Int) * (857239022410562603529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082E0AtanP5 * (q11EdgeS005G030082E0AtanDown ^ 2)) = N3.frac (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082E0AtanP5 * (q11EdgeS005G030082E0AtanDown ^ 2)) = q11EdgeS005G030082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082E0AtanDown ^ 2) 5 q11EdgeS005G030082E0AtanP5 q11EdgeS005G030082E0AtanP6 q11EdgeS005G030082E0AtanP5_exact hBridge19
def q11EdgeS005G030082E0AtanSeries : QI := ⟨((457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Rat) / (5005 * 2 ^ 520)), ((457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G030082E0AtanShifted : QI := ⟨((457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Rat) / (5005 * 2 ^ 520)), ((457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G030082E0AtanPositive : QI := ⟨((457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Rat) / (5005 * 2 ^ 520)), ((457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G030082E0AtanValue : QI := ⟨((-29271727009 : Rat) / 1099511627776), ((-29271727007 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d668ce45983771e9 : q11EdgeS005G030082E0AtanSeries.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25ed9ef050b6ae31 : q11EdgeS005G030082E0AtanSeries.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanSeries_exact : atser q11EdgeS005G030082E0AtanRatio = q11EdgeS005G030082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082E0AtanRatio q11EdgeS005G030082E0AtanDown q11EdgeS005G030082E0AtanUp q11EdgeS005G030082E0AtanH0 q11EdgeS005G030082E0AtanP6 q11EdgeS005G030082E0AtanSeries
    q11EdgeS005G030082E0AtanDown_exact q11EdgeS005G030082E0AtanUp_exact q11EdgeS005G030082E0AtanH0_exact q11EdgeS005G030082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0AtanDown = N3.frac (29278644477) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082E0AtanUp = N3.frac (14639322239) (549755813888) := by simp only [q11EdgeS005G030082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082E0AtanH0 = N3.frac (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c905afe321560cd7
  have hBridge7 : q11EdgeS005G030082E0AtanP6 = N3.frac (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ce550495f3e889d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29278644477 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29278644477 : Int) * (993931318053728057450163334880277917409844215592738588567640346413142570218016255251714842437466591562310763130058188710117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (29100961695851115378523163427540350502796797488294732957470718369431523473727306317721843016310656438917864826275533419566090856073809 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanH0) = N3.frac (29100961695851115378523163427540350502796797488294732957470718369431523473727306317721843016310656438917864826275533419566090856073809) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29278644477 : Int) * (396836484946521950366683530622220435726245566768618084607398617490404126740443705500954794259657959013046216384414786777102321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) = N3.frac (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) / (13 : Rat)) = N3.frac (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29100961695851115378523163427540350502796797488294732957470718369431523473727306317721843016310656438917864826275533419566090856073809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanH0) - ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) / (13 : Rat))) = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29100961695851115378523163427540350502796797488294732957470718369431523473727306317721843016310656438917864826275533419566090856073809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11618834358251578542462766878659134733952773247415734619812730245322856385887100110594944605177205805566417974289292905748539500810531117 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457351751606499602211654328852284412673118410963309648802133031993771335187590674978167998934002571176833252996235786535529969363882394817632935213885128357037 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanH0) + ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) / (13 : Rat))) = N3.frac (457351751606499602211654328852284412673118410963309648802133031993771335187590674978167998934002571176833252996235786535529969363882394817632935213885128357037) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14639322239 : Int) * 1099511627776 - (29278644477 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082E0AtanUp - q11EdgeS005G030082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((457351751606499602211654328852284412673118410963309648802133031993771335187590674978167998934002571176833252996235786535529969363882394817632935213885128357037 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanH0) + ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G030082E0AtanUp - q11EdgeS005G030082E0AtanDown)) = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082E0AtanSeries.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d668ce45983771e9
  have hBridge52 : q11EdgeS005G030082E0AtanSeries.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ed9ef050b6ae31
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanH0) - ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) / (13 : Rat))) = q11EdgeS005G030082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanH0) + ((q11EdgeS005G030082E0AtanDown * q11EdgeS005G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G030082E0AtanUp - q11EdgeS005G030082E0AtanDown)) = q11EdgeS005G030082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_95f36f1a8257d17e : q11EdgeS005G030082E0AtanShifted.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3147c742038f0614 : q11EdgeS005G030082E0AtanShifted.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanShifted_exact : atanS q11EdgeS005G030082E0AtanReduced = q11EdgeS005G030082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082E0AtanReduced q11EdgeS005G030082E0AtanRatio q11EdgeS005G030082E0AtanIndex q11EdgeS005G030082E0AtanSeries q11EdgeS005G030082E0AtanShifted
    q11EdgeS005G030082E0AtanIndex_exact q11EdgeS005G030082E0AtanRatio_exact q11EdgeS005G030082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0AtanSeries.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d668ce45983771e9
  have hBridge5 : q11EdgeS005G030082E0AtanSeries.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ed9ef050b6ae31
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G030082E0AtanSeries.lo) = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G030082E0AtanSeries.hi) = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G030082E0AtanShifted.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95f36f1a8257d17e
  have hBridge17 : q11EdgeS005G030082E0AtanShifted.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3147c742038f0614
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G030082E0AtanSeries.lo) = q11EdgeS005G030082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G030082E0AtanSeries.hi) = q11EdgeS005G030082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G030082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_22348501e0b58d8c : q11EdgeS005G030082E0AtanPositive.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab1d40a1168e4294 : q11EdgeS005G030082E0AtanPositive.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082E0AtanPositive_exact : atanP q11EdgeS005G030082E0AtanMagnitude = q11EdgeS005G030082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082E0AtanMagnitude q11EdgeS005G030082E0AtanReduced q11EdgeS005G030082E0AtanShifted q11EdgeS005G030082E0AtanPositive
    q11EdgeS005G030082E0AtanReduced_exact q11EdgeS005G030082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0AtanMagnitude = N3.frac (320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (320967795230860351039 : Int) * 1 ≤ (1 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082E0AtanShifted.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95f36f1a8257d17e
  have hBridge10 : q11EdgeS005G030082E0AtanShifted.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3147c742038f0614
  have hBridge11 : q11EdgeS005G030082E0AtanPositive.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22348501e0b58d8c
  have hBridge12 : q11EdgeS005G030082E0AtanPositive.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab1d40a1168e4294
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G030082E0AtanShifted.lo = q11EdgeS005G030082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G030082E0AtanShifted.hi = q11EdgeS005G030082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G030082E0AtanValue_exact : atanI q11EdgeS005G030082E0AtanArgument = q11EdgeS005G030082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082E0AtanArgument q11EdgeS005G030082E0AtanMagnitude q11EdgeS005G030082E0AtanPositive q11EdgeS005G030082E0AtanValue
    q11EdgeS005G030082E0AtanMagnitude_exact q11EdgeS005G030082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0AtanArgument = N3.frac (-320967795230860351039) (12053420822325000000000) := by simp only [q11EdgeS005G030082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-320967795230860351039 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082E0AtanPositive.lo = N3.frac (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22348501e0b58d8c
  have hBridge10 : q11EdgeS005G030082E0AtanPositive.hi = N3.frac (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab1d40a1168e4294
  have hBridge11 : (-q11EdgeS005G030082E0AtanPositive.hi) = N3.frac (-457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917) (((5005 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (-29271727009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) ≤ (-457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13864983287628536054536081134772340137240615337707264893816394191503463965844438590682987559828367082787973849649674226597955652571992018718204537016885683683328 rfl
  have hInt14 : (-457351751622123953705985869970349306808233208323581382506171212603821415770515660530960925862704703222666030311890720325792609511474111935907773081843110687917 : Int) * 1099511627776 < ((-29271727009 : Int)+1) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3314172856848314757206125614928846388976146500901356893193250615108357850608195679753717940926922941042710169607506620639942122397298882422761968781629746839551 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082E0AtanPositive.hi)) = N3.frac (-29271727009) 1099511627776 := root129_rdn_cert (-29271727009 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082E0AtanPositive.lo) = N3.frac (-457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947) (((5005 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : ((-29271727007 : Int)-1) * ((5005 * 2 ^ 520 : Nat) : Int) < (-457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13864983297465319532673781419391797904143654746543952987957529158566815245732164250021530973825965301096877027651135209814107471408263741706737122675028203143167 rfl
  have hInt19 : (-457351751606499602202707826396430697195422080466742115056989396593261219530334872689269399516869504091675145650249338065243827523679639280206559798261019396947 : Int) * 1099511627776 ≤ (-29271727007 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3314172847011531279068425330309388622073107092064668799052115648045006570720470020415174526929324722733806991606045637423790303561027159434229383123487227379712 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082E0AtanPositive.lo)) = N3.frac (-29271727007) 1099511627776 := root129_rup_cert (-29271727007 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082E0AtanValue.lo = N3.frac (-29271727009) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082E0AtanValue.hi = N3.frac (-29271727007) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-29271727009 : Int) * 1099511627776 = (-29271727009 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082E0AtanPositive.hi)) = q11EdgeS005G030082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-29271727007 : Int) * 1099511627776 = (-29271727007 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082E0AtanPositive.lo)) = q11EdgeS005G030082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082E0 : EV := ⟨⟨((10006057551 : Rat) / 1099511627776), ((10006057553 : Rat) / 1099511627776)⟩, ⟨((-91206238339 : Rat) / 137438953472), ((-729649906711 : Rat) / 1099511627776)⟩, ⟨((-29271727009 : Rat) / 1099511627776), ((-29271727007 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082E0AtU_exact : edge q11EdgeS005G030082E0U q11EdgeS005G030082Y = q11EdgeS005G030082E0 := by
  refine q11Edge082_exact q11EdgeS005G030082E0U q11EdgeS005G030082Y q11EdgeS005G030082E0LogArgument q11EdgeS005G030082E0AtanArgument q11EdgeS005G030082E0LogValue q11EdgeS005G030082E0AtanValue q11EdgeS005G030082E0
    q11EdgeS005G030082E0LogArgument_exact q11EdgeS005G030082E0AtanArgument_exact q11EdgeS005G030082E0LogValue_exact q11EdgeS005G030082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082E0U = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-320967795230860351039 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082E0LogValue.lo = N3.frac (-91206238339) (68719476736) := by simp only [q11EdgeS005G030082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082E0LogValue.hi = N3.frac (-729649906711) (549755813888) := by simp only [q11EdgeS005G030082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-91206238339 : Int) * (137438953472 : Int) = (-91206238339 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) = N3.frac (-91206238339) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-729649906711 : Int) * (1099511627776 : Int) = (-729649906711 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) = N3.frac (-729649906711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082E0AtanValue.lo = N3.frac (-29271727009) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082E0AtanValue.hi = N3.frac (-29271727007) (1099511627776) := by simp only [q11EdgeS005G030082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-729649906711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1829161534487 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1829161534487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-320967795230860351039 : Int) * (-1829161534487 : Int) * (25743489397224428190944272056320000 : Int) = (587101944845389720123704724781993 : Int) * 23413567211923171445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) - (1 : Rat))) = N3.frac (587101944845389720123704724781993) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-29271727009 : Int) * (80448404366326338096700850176 : Int) = (-1102576386986542789612265625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.lo) = N3.frac (-1102576386986542789612265625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((587101944845389720123704724781993 : Int) * 80448404366326338096700850176 + (-1102576386986542789612265625 : Int) * 25743489397224428190944272056320000) * (25743489397224428190944272056320000 : Int) = (234277501009696027447779724781993 : Int) * 25743489397224428190944272056320000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.lo)) = N3.frac (234277501009696027447779724781993) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-91206238339 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-228645191811 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) - (1 : Rat)) = N3.frac (-228645191811) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-320967795230860351039 : Int) * (-228645191811 : Int) * (3217936174653053523868034007040000 : Int) = (73387743105713835989866948141629 : Int) * 23413567211923171445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) - (1 : Rat))) = N3.frac (73387743105713835989866948141629) (3217936174653053523868034007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-29271727007 : Int) * (80448404366326338096700850176 : Int) = (-1102576386911208909472734375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.hi) = N3.frac (-1102576386911208909472734375) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((73387743105713835989866948141629 : Int) * 80448404366326338096700850176 + (-1102576386911208909472734375 : Int) * 3217936174653053523868034007040000) * (3217936174653053523868034007040000 : Int) = (29284687629265479610957573141629 : Int) * 3217936174653053523868034007040000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.hi)) = N3.frac (29284687629265479610957573141629) (3217936174653053523868034007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25743489397224428190944272056320000 : Nat) := by decide +kernel
  have hInt79 : (10006057551 : Int) * 25743489397224428190944272056320000 ≤ (234277501009696027447779724781993 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (234277501009696027447779724781993 : Int) * 1099511627776 < ((10006057551 : Int)+1) * 25743489397224428190944272056320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.lo))) = N3.frac (10006057551) 1099511627776 := root129_rdn_cert (10006057551 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3217936174653053523868034007040000 : Nat) := by decide +kernel
  have hInt83 : ((10006057553 : Int)-1) * 3217936174653053523868034007040000 < (29284687629265479610957573141629 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (29284687629265479610957573141629 : Int) * 1099511627776 ≤ (10006057553 : Int) * 3217936174653053523868034007040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.hi))) = N3.frac (10006057553) 1099511627776 := root129_rup_cert (10006057553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082E0.g.lo = N3.frac (10006057551) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (10006057551 : Int) * 1099511627776 = (10006057551 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.lo))) = q11EdgeS005G030082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082E0.g.hi = N3.frac (10006057553) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10006057553 : Int) * 1099511627776 = (10006057553 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082E0AtanValue.hi))) = q11EdgeS005G030082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082E0.l.lo = N3.frac (-91206238339) (137438953472) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-91206238339 : Int) * 137438953472 = (-91206238339 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.lo) = q11EdgeS005G030082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082E0.l.hi = N3.frac (-729649906711) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-729649906711 : Int) * 1099511627776 = (-729649906711 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082E0LogValue.hi) = q11EdgeS005G030082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082E0.a.lo = N3.frac (-29271727009) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-29271727009 : Int) * 1099511627776 = (-29271727009 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082E0AtanValue.lo = q11EdgeS005G030082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082E0.a.hi = N3.frac (-29271727007) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-29271727007 : Int) * 1099511627776 = (-29271727007 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082E0AtanValue.hi = q11EdgeS005G030082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082E0_exact : edge (q11EdgeS005G030082X) q11EdgeS005G030082Y = q11EdgeS005G030082E0 := by
  rw [q11EdgeS005G030082E0U_exact]
  exact q11EdgeS005G030082E0AtU_exact

end Li2Lean.P0.Q11Data
end
