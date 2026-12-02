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

def q11EdgeS005G030082P02U : Rat := ((-12027751401192446073539 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082P02LogArgument : Rat := ((289951757288944729080693973047498578195984521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082P02AtanArgument : Rat := ((-12027751401192446073539 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082P02U_exact : q11EdgeS005G030082X - pinnedEdge 2 = q11EdgeS005G030082P02U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (16 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (-12027751401192446073539 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 2) = N3.frac (-12027751401192446073539) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P02U = N3.frac (-12027751401192446073539) (23413567211923171445000) := by simp only [q11EdgeS005G030082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-12027751401192446073539 : Int) * 23413567211923171445000 = (-12027751401192446073539 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 2) = q11EdgeS005G030082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P02LogArgument_exact : q11EdgeS005G030082P02U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P02LogArgument := by
  have hBridge1 : q11EdgeS005G030082P02U = N3.frac (-12027751401192446073539) (23413567211923171445000) := by simp only [q11EdgeS005G030082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12027751401192446073539 : Int) * (-12027751401192446073539 : Int) * (548195129587243791871419225306863388025000000 : Int) = (144666803768886849862288348047498578195984521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02U * q11EdgeS005G030082P02U) = N3.frac (144666803768886849862288348047498578195984521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02U ^ 2) = (q11EdgeS005G030082P02U * q11EdgeS005G030082P02U) := pow_two q11EdgeS005G030082P02U
  have hBridge8 : (q11EdgeS005G030082P02U ^ 2) = N3.frac (144666803768886849862288348047498578195984521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144666803768886849862288348047498578195984521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (289951757288944729080693973047498578195984521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P02U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (289951757288944729080693973047498578195984521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P02LogArgument = N3.frac (289951757288944729080693973047498578195984521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (289951757288944729080693973047498578195984521 : Int) * 548195129587243791871419225306863388025000000 = (289951757288944729080693973047498578195984521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P02U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P02AtanArgument_exact : q11EdgeS005G030082P02U / q11EdgeS005G030082Y = q11EdgeS005G030082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P02U = N3.frac (-12027751401192446073539) (23413567211923171445000) := by simp only [q11EdgeS005G030082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12027751401192446073539 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (-12027751401192446073539 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02U / q11EdgeS005G030082Y) = N3.frac (-12027751401192446073539) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P02AtanArgument = N3.frac (-12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12027751401192446073539 : Int) * 12053420822325000000000 = (-12027751401192446073539 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P02U / q11EdgeS005G030082Y) = q11EdgeS005G030082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P02LogK : Int := -1
def q11EdgeS005G030082P02LogDown : Rat := ((1163108942151 : Rat) / 1099511627776)
def q11EdgeS005G030082P02LogUp : Rat := ((145388617769 : Rat) / 137438953472)
def q11EdgeS005G030082P02LogY : Rat := ((63597314375 : Rat) / 2262620569927)
theorem q11EdgeS005G030082P02LogK_exact : logRed q11EdgeS005G030082P02LogArgument = q11EdgeS005G030082P02LogK := by
  have hBridge1 : q11EdgeS005G030082P02LogArgument = N3.frac (289951757288944729080693973047498578195984521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (230049233362797596310703606655074957722197881 : Int) * 289951757288944729080693973047498578195984521 + (-121677803899390649176007181226124879245014111 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P02LogArgument.num = (289951757288944729080693973047498578195984521 : Int) ∧ q11EdgeS005G030082P02LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (230049233362797596310703606655074957722197881) (-121677803899390649176007181226124879245014111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 289951757288944729080693973047498578195984521 := by decide +kernel
  have hInt6 : (289951757288944729080693973047498578195984521 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 289951757288944729080693973047498578195984521 = 147 := N3.log2 hInt5 hInt6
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
  have hInt22 : (289951757288944729080693973047498578195984521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (289951757288944729080693973047498578195984521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082P02LogArgument / pow2z (-1 : Int)) = N3.frac (289951757288944729080693973047498578195984521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (289951757288944729080693973047498578195984521 : Int) * 3 ≤ (4 : Int) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (274097564793621895935709612653431694012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 274097564793621895935709612653431694012500000 ≤ (289951757288944729080693973047498578195984521 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (147 : Int) - 148 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 289951757288944729080693973047498578195984521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G030082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G030082P02LogDown_exact : rdn (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK) = q11EdgeS005G030082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G030082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G030082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G030082P02LogArgument = N3.frac (289951757288944729080693973047498578195984521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (289951757288944729080693973047498578195984521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (289951757288944729080693973047498578195984521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK) = N3.frac (289951757288944729080693973047498578195984521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (274097564793621895935709612653431694012500000 : Nat) := by decide +kernel
  have hInt18 : (1163108942151 : Int) * 274097564793621895935709612653431694012500000 ≤ (289951757288944729080693973047498578195984521 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (289951757288944729080693973047498578195984521 : Int) * 1099511627776 < ((1163108942151 : Int)+1) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK)) = N3.frac (1163108942151) 1099511627776 := root129_rdn_cert (1163108942151 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P02LogDown = N3.frac (1163108942151) (1099511627776) := by simp only [q11EdgeS005G030082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1163108942151 : Int) * 1099511627776 = (1163108942151 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK)) = q11EdgeS005G030082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G030082P02LogUp_exact : rup (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK) = q11EdgeS005G030082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G030082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G030082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G030082P02LogArgument = N3.frac (289951757288944729080693973047498578195984521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (289951757288944729080693973047498578195984521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (289951757288944729080693973047498578195984521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK) = N3.frac (289951757288944729080693973047498578195984521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (274097564793621895935709612653431694012500000 : Nat) := by decide +kernel
  have hInt25 : ((1163108942152 : Int)-1) * 274097564793621895935709612653431694012500000 < (289951757288944729080693973047498578195984521 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (289951757288944729080693973047498578195984521 : Int) * 1099511627776 ≤ (1163108942152 : Int) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK)) = N3.frac (1163108942152) 1099511627776 := root129_rup_cert (1163108942152 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G030082P02LogUp = N3.frac (145388617769) (137438953472) := by simp only [q11EdgeS005G030082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1163108942152 : Int) * 137438953472 = (145388617769 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G030082P02LogArgument / pow2z q11EdgeS005G030082P02LogK)) = q11EdgeS005G030082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G030082P02LogY_exact : logCoordinate q11EdgeS005G030082P02LogDown = q11EdgeS005G030082P02LogY := by
  have hBridge1 : q11EdgeS005G030082P02LogDown = N3.frac (1163108942151) (1099511627776) := by simp only [q11EdgeS005G030082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1163108942151 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (63597314375 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P02LogDown - (1 : Rat)) = N3.frac (63597314375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1163108942151 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2262620569927 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P02LogDown + (1 : Rat)) = N3.frac (2262620569927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63597314375 : Int) * 1099511627776 * (2262620569927 : Int) = (63597314375 : Int) * 1099511627776 * (2262620569927 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P02LogDown - (1 : Rat)) / (q11EdgeS005G030082P02LogDown + (1 : Rat))) = N3.frac (63597314375) (2262620569927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P02LogDown = ((q11EdgeS005G030082P02LogDown - (1 : Rat)) / (q11EdgeS005G030082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P02LogDown = N3.frac (63597314375) (2262620569927) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63597314375 : Int) * 2262620569927 = (63597314375 : Int) * 2262620569927 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P02LogDown = q11EdgeS005G030082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P02LogH0 : Rat := ((348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876 : Rat) / 348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251)
def q11EdgeS005G030082P02LogH1 : Rat := ((22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673 : Rat) / 68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019)
def q11EdgeS005G030082P02LogH2 : Rat := ((13290788403901639243076857294938973811923073918042427854109081660047858040736 : Rat) / 66416438796088028896896470053275239600669435839951391023833347052822952313055)
def q11EdgeS005G030082P02LogH3 : Rat := ((2596265340823778298750126034661821862222085708873359 : Rat) / 18162689513988821287884206273027067848172644179301013)
def q11EdgeS005G030082P02LogH4 : Rat := ((56350371843586018499404244 : Rat) / 506825732502221447381747571)
def q11EdgeS005G030082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P02LogP1 : Rat := ((4044618395712581640625 : Rat) / 5119451843456782296785329)
def q11EdgeS005G030082P02LogP2 : Rat := ((16358937966936617648730081188305816650390625 : Rat) / 26208787177473046591463501115479174384087509638241)
def q11EdgeS005G030082P02LogP3 : Rat := ((66165661435392824396497631773585576110619614203512668609619140625 : Rat) / 134174623830480866458376707178333817375089769373639173785521913238026166289)
def q11EdgeS005G030082P02LogP4 : Rat := ((267614851406080357183749606295189504196833384819071744248448260151781141757965087890625 : Rat) / 686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081)
def q11EdgeS005G030082P02LogP5 : Rat := ((1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625 : Rat) / 3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649)
def q11EdgeS005G030082P02LogP6 : Rat := ((4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625 : Rat) / 18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521)
theorem q11EdgeS005G030082P02LogH6_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 6 0 = q11EdgeS005G030082P02LogH6 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P02LogH5_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 5 1 = q11EdgeS005G030082P02LogH5 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4044618395712581640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5119451843456782296785329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH6)) = q11EdgeS005G030082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 5 0 q11EdgeS005G030082P02LogH6 q11EdgeS005G030082P02LogH5 q11EdgeS005G030082P02LogH6_exact hBridge32
theorem q11EdgeS005G030082P02LogH4_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 4 2 = q11EdgeS005G030082P02LogH4 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH4 = N3.frac (56350371843586018499404244) (506825732502221447381747571) := by simp only [q11EdgeS005G030082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56313970278024605264638619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4044618395712581640625 : Int) * (1 : Int) * (56313970278024605264638619 : Int) = (4044618395712581640625 : Int) * 5119451843456782296785329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH5) = N3.frac (4044618395712581640625) (56313970278024605264638619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56313970278024605264638619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (506825732502221447381747571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56313970278024605264638619 + (4044618395712581640625 : Int) * 9) * (506825732502221447381747571 : Int) = (56350371843586018499404244 : Int) * 9 * 56313970278024605264638619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH5)) = N3.frac (56350371843586018499404244) (506825732502221447381747571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506825732502221447381747571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (506825732502221447381747571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56350371843586018499404244 : Int) * 506825732502221447381747571 = (56350371843586018499404244 : Int) * 506825732502221447381747571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH5)) = q11EdgeS005G030082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 4 1 q11EdgeS005G030082P02LogH5 q11EdgeS005G030082P02LogH4 q11EdgeS005G030082P02LogH5_exact hBridge32
theorem q11EdgeS005G030082P02LogH3_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 3 3 = q11EdgeS005G030082P02LogH3 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH3 = N3.frac (2596265340823778298750126034661821862222085708873359) (18162689513988821287884206273027067848172644179301013) := by simp only [q11EdgeS005G030082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P02LogH4 = N3.frac (56350371843586018499404244) (506825732502221447381747571) := by simp only [q11EdgeS005G030082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (506825732502221447381747571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2594669930569831612554886610432438264024663454185859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4044618395712581640625 : Int) * (56350371843586018499404244 : Int) * (2594669930569831612554886610432438264024663454185859 : Int) = (227915750563812313605632032769085456774607812500 : Int) * 5119451843456782296785329 * 506825732502221447381747571 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH4) = N3.frac (227915750563812313605632032769085456774607812500) (2594669930569831612554886610432438264024663454185859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2594669930569831612554886610432438264024663454185859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18162689513988821287884206273027067848172644179301013 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2594669930569831612554886610432438264024663454185859 + (227915750563812313605632032769085456774607812500 : Int) * 7) * (18162689513988821287884206273027067848172644179301013 : Int) = (2596265340823778298750126034661821862222085708873359 : Int) * 7 * 2594669930569831612554886610432438264024663454185859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH4)) = N3.frac (2596265340823778298750126034661821862222085708873359) (18162689513988821287884206273027067848172644179301013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18162689513988821287884206273027067848172644179301013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18162689513988821287884206273027067848172644179301013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2596265340823778298750126034661821862222085708873359 : Int) * 18162689513988821287884206273027067848172644179301013 = (2596265340823778298750126034661821862222085708873359 : Int) * 18162689513988821287884206273027067848172644179301013 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH4)) = q11EdgeS005G030082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 3 2 q11EdgeS005G030082P02LogH4 q11EdgeS005G030082P02LogH3 q11EdgeS005G030082P02LogH4_exact hBridge32
theorem q11EdgeS005G030082P02LogH2_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 2 4 = q11EdgeS005G030082P02LogH2 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH2 = N3.frac (13290788403901639243076857294938973811923073918042427854109081660047858040736) (66416438796088028896896470053275239600669435839951391023833347052822952313055) := by simp only [q11EdgeS005G030082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P02LogH3 = N3.frac (2596265340823778298750126034661821862222085708873359) (18162689513988821287884206273027067848172644179301013) := by simp only [q11EdgeS005G030082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18162689513988821287884206273027067848172644179301013 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13283287759217605779379294010655047920133887167990278204766669410564590462611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4044618395712581640625 : Int) * (2596265340823778298750126034661821862222085708873359 : Int) * (13283287759217605779379294010655047920133887167990278204766669410564590462611 : Int) = (1500128936806692739512656856785178357837350010429929868482449896653515625 : Int) * 5119451843456782296785329 * 18162689513988821287884206273027067848172644179301013 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH3) = N3.frac (1500128936806692739512656856785178357837350010429929868482449896653515625) (13283287759217605779379294010655047920133887167990278204766669410564590462611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13283287759217605779379294010655047920133887167990278204766669410564590462611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66416438796088028896896470053275239600669435839951391023833347052822952313055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13283287759217605779379294010655047920133887167990278204766669410564590462611 + (1500128936806692739512656856785178357837350010429929868482449896653515625 : Int) * 5) * (66416438796088028896896470053275239600669435839951391023833347052822952313055 : Int) = (13290788403901639243076857294938973811923073918042427854109081660047858040736 : Int) * 5 * 13283287759217605779379294010655047920133887167990278204766669410564590462611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH3)) = N3.frac (13290788403901639243076857294938973811923073918042427854109081660047858040736) (66416438796088028896896470053275239600669435839951391023833347052822952313055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66416438796088028896896470053275239600669435839951391023833347052822952313055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66416438796088028896896470053275239600669435839951391023833347052822952313055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13290788403901639243076857294938973811923073918042427854109081660047858040736 : Int) * 66416438796088028896896470053275239600669435839951391023833347052822952313055 = (13290788403901639243076857294938973811923073918042427854109081660047858040736 : Int) * 66416438796088028896896470053275239600669435839951391023833347052822952313055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH3)) = q11EdgeS005G030082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 2 3 q11EdgeS005G030082P02LogH3 q11EdgeS005G030082P02LogH2 q11EdgeS005G030082P02LogH3_exact hBridge32
theorem q11EdgeS005G030082P02LogH1_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 1 5 = q11EdgeS005G030082P02LogH1 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH1 = N3.frac (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673) (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019) := by simp only [q11EdgeS005G030082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P02LogH2 = N3.frac (13290788403901639243076857294938973811923073918042427854109081660047858040736) (66416438796088028896896470053275239600669435839951391023833347052822952313055) := by simp only [q11EdgeS005G030082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66416438796088028896896470053275239600669435839951391023833347052822952313055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4044618395712581640625 : Int) * (13290788403901639243076857294938973811923073918042427854109081660047858040736 : Int) * (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) = (10751233454388806331850897731371740805264789712402636057600357609485190153787697227480951392500000 : Int) * 5119451843456782296785329 * 66416438796088028896896470053275239600669435839951391023833347052822952313055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH2) = N3.frac (10751233454388806331850897731371740805264789712402636057600357609485190153787697227480951392500000) (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 + (10751233454388806331850897731371740805264789712402636057600357609485190153787697227480951392500000 : Int) * 3) * (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) = (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673 : Int) * 3 * 68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH2)) = N3.frac (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673) (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673 : Int) * 68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 = (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673 : Int) * 68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH2)) = q11EdgeS005G030082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 1 4 q11EdgeS005G030082P02LogH2 q11EdgeS005G030082P02LogH1 q11EdgeS005G030082P02LogH2_exact hBridge32
theorem q11EdgeS005G030082P02LogH0_exact : hsum (q11EdgeS005G030082P02LogY ^ 2) 0 6 = q11EdgeS005G030082P02LogH0 := by
  have hBridge1 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge8 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P02LogH0 = N3.frac (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876) (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251) := by simp only [q11EdgeS005G030082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P02LogH1 = N3.frac (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673) (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019) := by simp only [q11EdgeS005G030082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4044618395712581640625 : Int) * (22678468568818883085267398345422436145519587559033862668572873543839262158239111214365292284148444673 : Int) * (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) = (91725751160034438289658328269068053759687950681340158323103321633723717505680949316080153652192622278951712221128381640625 : Int) * 5119451843456782296785329 * 68003152006093482836806642343073193214142968307964380097545819558689330904255970551413433998267834019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH1) = N3.frac (91725751160034438289658328269068053759687950681340158323103321633723717505680949316080153652192622278951712221128381640625) (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 + (91725751160034438289658328269068053759687950681340158323103321633723717505680949316080153652192622278951712221128381640625 : Int) * 1) * (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) = (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876 : Int) * 1 * 348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH1)) = N3.frac (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876) (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876 : Int) * 348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 = (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876 : Int) * 348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P02LogY ^ 2) * q11EdgeS005G030082P02LogH1)) = q11EdgeS005G030082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 0 5 q11EdgeS005G030082P02LogH1 q11EdgeS005G030082P02LogH0 q11EdgeS005G030082P02LogH1_exact hBridge32
theorem q11EdgeS005G030082P02LogP0_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P02LogP0 := by
  have hBridge1 : q11EdgeS005G030082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P02LogP1_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P02LogP1 := by
  have hBridge1 : q11EdgeS005G030082P02LogP1 = N3.frac (4044618395712581640625) (5119451843456782296785329) := by simp only [q11EdgeS005G030082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge10 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4044618395712581640625 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 1 * 5119451843456782296785329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P02LogP0 * (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4044618395712581640625 : Int) * 5119451843456782296785329 = (4044618395712581640625 : Int) * 5119451843456782296785329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P02LogP0 * (q11EdgeS005G030082P02LogY ^ 2)) = q11EdgeS005G030082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 0 q11EdgeS005G030082P02LogP0 q11EdgeS005G030082P02LogP1 q11EdgeS005G030082P02LogP0_exact hBridge19
theorem q11EdgeS005G030082P02LogP2_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P02LogP2 := by
  have hBridge1 : q11EdgeS005G030082P02LogP2 = N3.frac (16358937966936617648730081188305816650390625) (26208787177473046591463501115479174384087509638241) := by simp only [q11EdgeS005G030082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P02LogP1 = N3.frac (4044618395712581640625) (5119451843456782296785329) := by simp only [q11EdgeS005G030082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge10 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge9.trans hBridge8
  have hInt11 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26208787177473046591463501115479174384087509638241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4044618395712581640625 : Int) * (4044618395712581640625 : Int) * (26208787177473046591463501115479174384087509638241 : Int) = (16358937966936617648730081188305816650390625 : Int) * 5119451843456782296785329 * 5119451843456782296785329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P02LogP1 * (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (16358937966936617648730081188305816650390625) (26208787177473046591463501115479174384087509638241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26208787177473046591463501115479174384087509638241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26208787177473046591463501115479174384087509638241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16358937966936617648730081188305816650390625 : Int) * 26208787177473046591463501115479174384087509638241 = (16358937966936617648730081188305816650390625 : Int) * 26208787177473046591463501115479174384087509638241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P02LogP1 * (q11EdgeS005G030082P02LogY ^ 2)) = q11EdgeS005G030082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 1 q11EdgeS005G030082P02LogP1 q11EdgeS005G030082P02LogP2 q11EdgeS005G030082P02LogP1_exact hBridge19
theorem q11EdgeS005G030082P02LogP3_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P02LogP3 := by
  have hBridge1 : q11EdgeS005G030082P02LogP3 = N3.frac (66165661435392824396497631773585576110619614203512668609619140625) (134174623830480866458376707178333817375089769373639173785521913238026166289) := by simp only [q11EdgeS005G030082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P02LogP2 = N3.frac (16358937966936617648730081188305816650390625) (26208787177473046591463501115479174384087509638241) := by simp only [q11EdgeS005G030082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge10 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge9.trans hBridge8
  have hInt11 : (26208787177473046591463501115479174384087509638241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (134174623830480866458376707178333817375089769373639173785521913238026166289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16358937966936617648730081188305816650390625 : Int) * (4044618395712581640625 : Int) * (134174623830480866458376707178333817375089769373639173785521913238026166289 : Int) = (66165661435392824396497631773585576110619614203512668609619140625 : Int) * 26208787177473046591463501115479174384087509638241 * 5119451843456782296785329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P02LogP2 * (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (66165661435392824396497631773585576110619614203512668609619140625) (134174623830480866458376707178333817375089769373639173785521913238026166289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134174623830480866458376707178333817375089769373639173785521913238026166289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (134174623830480866458376707178333817375089769373639173785521913238026166289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66165661435392824396497631773585576110619614203512668609619140625 : Int) * 134174623830480866458376707178333817375089769373639173785521913238026166289 = (66165661435392824396497631773585576110619614203512668609619140625 : Int) * 134174623830480866458376707178333817375089769373639173785521913238026166289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P02LogP2 * (q11EdgeS005G030082P02LogY ^ 2)) = q11EdgeS005G030082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 2 q11EdgeS005G030082P02LogP2 q11EdgeS005G030082P02LogP3 q11EdgeS005G030082P02LogP2_exact hBridge19
theorem q11EdgeS005G030082P02LogP4_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P02LogP4 := by
  have hBridge1 : q11EdgeS005G030082P02LogP4 = N3.frac (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625) (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081) := by simp only [q11EdgeS005G030082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P02LogP3 = N3.frac (66165661435392824396497631773585576110619614203512668609619140625) (134174623830480866458376707178333817375089769373639173785521913238026166289) := by simp only [q11EdgeS005G030082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge10 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge9.trans hBridge8
  have hInt11 : (134174623830480866458376707178333817375089769373639173785521913238026166289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66165661435392824396497631773585576110619614203512668609619140625 : Int) * (4044618395712581640625 : Int) * (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 : Int) = (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625 : Int) * 134174623830480866458376707178333817375089769373639173785521913238026166289 * 5119451843456782296785329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P02LogP3 * (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625) (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625 : Int) * 686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 = (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625 : Int) * 686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P02LogP3 * (q11EdgeS005G030082P02LogY ^ 2)) = q11EdgeS005G030082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 3 q11EdgeS005G030082P02LogP3 q11EdgeS005G030082P02LogP4 q11EdgeS005G030082P02LogP3_exact hBridge19
theorem q11EdgeS005G030082P02LogP5_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P02LogP5 := by
  have hBridge1 : q11EdgeS005G030082P02LogP5 = N3.frac (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625) (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649) := by simp only [q11EdgeS005G030082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P02LogP4 = N3.frac (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625) (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081) := by simp only [q11EdgeS005G030082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge10 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge9.trans hBridge8
  have hInt11 : (686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (267614851406080357183749606295189504196833384819071744248448260151781141757965087890625 : Int) * (4044618395712581640625 : Int) * (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 : Int) = (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625 : Int) * 686900525314075584210168104475486800142858265737013940379250702613023544487434045973873070689574081 * 5119451843456782296785329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P02LogP4 * (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625) (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625 : Int) * 3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 = (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625 : Int) * 3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P02LogP4 * (q11EdgeS005G030082P02LogY ^ 2)) = q11EdgeS005G030082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 4 q11EdgeS005G030082P02LogP4 q11EdgeS005G030082P02LogP5 q11EdgeS005G030082P02LogP4_exact hBridge19
theorem q11EdgeS005G030082P02LogP6_exact : (q11EdgeS005G030082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P02LogP6 := by
  have hBridge1 : q11EdgeS005G030082P02LogP6 = N3.frac (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625) (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521) := by simp only [q11EdgeS005G030082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P02LogP5 = N3.frac (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625) (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649) := by simp only [q11EdgeS005G030082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge10 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge9.trans hBridge8
  have hInt11 : (3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1082399950962921657384124381718113567728465973935191179896155395521779166797751249760040082037448883056640625 : Int) * (4044618395712581640625 : Int) * (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 : Int) = (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625 : Int) * 3516554160590576403042059270914287045093996255421717270286569227294712968111873386187302655427096698993250999712842499457649 * 5119451843456782296785329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P02LogP5 * (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625) (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625 : Int) * 18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 = (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625 : Int) * 18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P02LogP5 * (q11EdgeS005G030082P02LogY ^ 2)) = q11EdgeS005G030082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02LogY ^ 2) 5 q11EdgeS005G030082P02LogP5 q11EdgeS005G030082P02LogP6 q11EdgeS005G030082P02LogP5_exact hBridge19
def q11EdgeS005G030082P02LogPositive : QI := ⟨((-350148683247 : Rat) / 549755813888), ((-175074341623 : Rat) / 274877906944)⟩
theorem q11EdgeS005G030082P02LogPositive_exact : logPos q11EdgeS005G030082P02LogArgument q11EdgeS005G030082P02LogK = q11EdgeS005G030082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P02LogArgument q11EdgeS005G030082P02LogK q11EdgeS005G030082P02LogDown q11EdgeS005G030082P02LogUp q11EdgeS005G030082P02LogY q11EdgeS005G030082P02LogH0 q11EdgeS005G030082P02LogP6 q11EdgeS005G030082P02LogPositive
    q11EdgeS005G030082P02LogDown_exact q11EdgeS005G030082P02LogUp_exact q11EdgeS005G030082P02LogY_exact q11EdgeS005G030082P02LogH0_exact q11EdgeS005G030082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P02LogDown = N3.frac (1163108942151) (1099511627776) := by simp only [q11EdgeS005G030082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P02LogUp = N3.frac (145388617769) (137438953472) := by simp only [q11EdgeS005G030082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P02LogY = N3.frac (63597314375) (2262620569927) := by simp only [q11EdgeS005G030082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P02LogH0 = N3.frac (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876) (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251) := by simp only [q11EdgeS005G030082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P02LogP6 = N3.frac (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625) (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521) := by simp only [q11EdgeS005G030082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1163108942151 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2262620569927 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2262620569927 ≤ (63597314375 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63597314375 : Int) * (348230587649627098339453526148783485518065317237431349916693456823810307560581146181859043040934765822610800683792535827947876 : Int) * (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) = (22146530157744326924613266368186466352300659722133028078132583834129353115295718511425520482210984295887584574357618868328451981085517500 : Int) * 2262620569927 * 348138861898467063901163867820514417464305629286750009758370353502176583843075465232542962887282573200331848971571407446307251 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0) = N3.frac (22146530157744326924613266368186466352300659722133028078132583834129353115295718511425520482210984295887584574357618868328451981085517500) (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (22146530157744326924613266368186466352300659722133028078132583834129353115295718511425520482210984295887584574357618868328451981085517500 : Int) * (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) = (44293060315488653849226532736372932704601319444266056156265167668258706230591437022851040964421968591775169148715237736656903962171035000 : Int) * 1 * 787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) = N3.frac (44293060315488653849226532736372932704601319444266056156265167668258706230591437022851040964421968591775169148715237736656903962171035000) (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40733572750975804285768031364770167242943859446102551173912654878739239390530471226331759145883820181511000058675064150188081887345901190954622647654239344668967 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63597314375 : Int) * (4377894753183029231269295318427207338487388965681887122270971320899320570028813126009384564860628330507097416557371616363525390625 : Int) * (40733572750975804285768031364770167242943859446102551173912654878739239390530471226331759145883820181511000058675064150188081887345901190954622647654239344668967 : Int) = (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * 2262620569927 * 18002829680051044021230549308724793102398414658882746497797063417079437680519836420036483273263304355294189372905568508293986025439237552238680031521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) = N3.frac (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375) (40733572750975804285768031364770167242943859446102551173912654878739239390530471226331759145883820181511000058675064150188081887345901190954622647654239344668967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2262620569927 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (63597314375 : Int) * (63597314375 : Int) * (5119451843456782296785329 : Int) = (4044618395712581640625 : Int) * 2262620569927 * 2262620569927 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) = N3.frac (4044618395712581640625) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082P02LogY ^ 2) = (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogY) := pow_two q11EdgeS005G030082P02LogY
  have hBridge38 : (q11EdgeS005G030082P02LogY ^ 2) = N3.frac (4044618395712581640625) (5119451843456782296785329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5119451843456782296785329 - (4044618395712581640625 : Int) * 1) * (5119451843456782296785329 : Int) = (5115407225061069715144704 : Int) * 1 * 5119451843456782296785329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2)) = N3.frac (5115407225061069715144704) (5119451843456782296785329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40733572750975804285768031364770167242943859446102551173912654878739239390530471226331759145883820181511000058675064150188081887345901190954622647654239344668967 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5119451843456782296785329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (40701391227892964039919133064955194301979743733173248140299300666036938132505488146764409706792663459020503885765623200936549958962272657332481779147219341934592 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5115407225061069715144704 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * 5119451843456782296785329 * (40701391227892964039919133064955194301979743733173248140299300666036938132505488146764409706792663459020503885765623200936549958962272657332481779147219341934592 : Int) = (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * 40733572750975804285768031364770167242943859446102551173912654878739239390530471226331759145883820181511000058675064150188081887345901190954622647654239344668967 * (5115407225061069715144704 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))) = N3.frac (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375) (40701391227892964039919133064955194301979743733173248140299300666036938132505488146764409706792663459020503885765623200936549958962272657332481779147219341934592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (40701391227892964039919133064955194301979743733173248140299300666036938132505488146764409706792663459020503885765623200936549958962272657332481779147219341934592 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * (20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 : Int) = (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * 1 * 40701391227892964039919133064955194301979743733173248140299300666036938132505488146764409706792663459020503885765623200936549958962272657332481779147219341934592 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2)))) = N3.frac (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375) (20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G030082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G030082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G030082P02LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G030082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((145388617769 : Int) * 1099511627776 - (1163108942151 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082P02LogUp - q11EdgeS005G030082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1163108942151 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1163108942151 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1163108942151 : Int) = (1 : Int) * 1099511627776 * (1163108942151 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082P02LogUp - q11EdgeS005G030082P02LogDown) / q11EdgeS005G030082P02LogDown) = N3.frac (1) (1163108942151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((44293060315488653849226532736372932704601319444266056156265167668258706230591437022851040964421968591775169148715237736656903962171035000 : Int) * 20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 - (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * 787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677) * (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) = (37762840126319400637847321051934727939917571089325858940781126648319752579422396362593070467969882995161969066115006728285461196113435244638295641095701251205625 : Int) * 787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 * 20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) = N3.frac (37762840126319400637847321051934727939917571089325858940781126648319752579422396362593070467969882995161969066115006728285461196113435244638295641095701251205625) (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((37762840126319400637847321051934727939917571089325858940781126648319752579422396362593070467969882995161969066115006728285461196113435244638295641095701251205625 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768) * (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 : Int) = (-203960447479544651094886004434304803116191901354992511453124605972932729481846740608389681775628617821679415697168120143842602082669152002092891407973730230945102478710771127987 : Int) * 671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogK : Rat) * L2.hi)) = N3.frac (-203960447479544651094886004434304803116191901354992511453124605972932729481846740608389681775628617821679415697168120143842602082669152002092891407973730230945102478710771127987) (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((44293060315488653849226532736372932704601319444266056156265167668258706230591437022851040964421968591775169148715237736656903962171035000 : Int) * 20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 + (278422348918844141935847954650730835659089513023377061558331027031843098016026631182945319371713957995291277569549492909573018550872802734375 : Int) * 787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677) * (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) = (37762840126319400656223196080578441307683536096274094094281034507862638642272244146694714937027640653236360144648127955974685515703701776670114865453306231674375 : Int) * 787706150122446693331689718606672026585407605116100689589056740799835242570013309076927032275536505234829944465586586736941243909172640677 * 20350695613946482019959566532477597150989871866586624070149650333018469066252744073382204853396331729510251942882811600468274979481136328666240889573609670967296 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) = N3.frac (37762840126319400656223196080578441307683536096274094094281034507862638642272244146694714937027640653236360144648127955974685515703701776670114865453306231674375) (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1163108942151 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((37762840126319400656223196080578441307683536096274094094281034507862638642272244146694714937027640653236360144648127955974685515703701776670114865453306231674375 : Int) * 1163108942151 + (1 : Int) * 671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768) * (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) = (37762840126896795370443394470912384539143392999370818269607470304313291891334412253195226365767078144743861499457766767554622042635572496271344635885421312103943 : Int) * 671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 * 1163108942151 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogUp - q11EdgeS005G030082P02LogDown) / q11EdgeS005G030082P02LogDown)) = N3.frac (37762840126896795370443394470912384539143392999370818269607470304313291891334412253195226365767078144743861499457766767554622042635572496271344635885421312103943) (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((37762840126896795370443394470912384539143392999370818269607470304313291891334412253195226365767078144743861499457766767554622042635572496271344635885421312103943 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768) * (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 : Int) = (-203960447479269327831113208578669212321683688499836223289553720587614498897593928055178581494397912701591074368783320669916535130613568985483460108233607645770396997488652216653 : Int) * 671572955260233906658665695571760705982665771597358594314938460989609479186340554421612760162078947073838314115132782815453074322877498845985949355929119141920768 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogUp - q11EdgeS005G030082P02LogDown) / q11EdgeS005G030082P02LogDown)) + ((q11EdgeS005G030082P02LogK : Rat) * L2.lo)) = N3.frac (-203960447479269327831113208578669212321683688499836223289553720587614498897593928055178581494397912701591074368783320669916535130613568985483460108233607645770396997488652216653) (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-700297366494 : Int) * 320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 ≤ (-203960447479544651094886004434304803116191901354992511453124605972932729481846740608389681775628617821679415697168120143842602082669152002092891407973730230945102478710771127987 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-203960447479544651094886004434304803116191901354992511453124605972932729481846740608389681775628617821679415697168120143842602082669152002092891407973730230945102478710771127987 : Int) * 1099511627776 < ((-700297366494 : Int)+1) * 320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogK : Rat) * L2.hi))) = N3.frac (-700297366494) 1099511627776 := root129_rdn_cert (-700297366494 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-700297366492 : Int)-1) * 320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 < (-203960447479269327831113208578669212321683688499836223289553720587614498897593928055178581494397912701591074368783320669916535130613568985483460108233607645770396997488652216653 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-203960447479269327831113208578669212321683688499836223289553720587614498897593928055178581494397912701591074368783320669916535130613568985483460108233607645770396997488652216653 : Int) * 1099511627776 ≤ (-700297366492 : Int) * 320230939512364343003590438638573029509861837195090577275723677153401126473589207850271587449111436402243763978544608504988228951872586653702711751904067584000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogUp - q11EdgeS005G030082P02LogDown) / q11EdgeS005G030082P02LogDown)) + ((q11EdgeS005G030082P02LogK : Rat) * L2.lo))) = N3.frac (-700297366492) 1099511627776 := root129_rup_cert (-700297366492 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082P02LogPositive.lo = N3.frac (-350148683247) (549755813888) := by simp only [q11EdgeS005G030082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082P02LogPositive.hi = N3.frac (-175074341623) (274877906944) := by simp only [q11EdgeS005G030082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-700297366494 : Int) * 549755813888 = (-350148683247 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogK : Rat) * L2.hi))) = q11EdgeS005G030082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-700297366492 : Int) * 274877906944 = (-175074341623 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P02LogY * q11EdgeS005G030082P02LogP6) / ((1 : Rat) - (q11EdgeS005G030082P02LogY ^ 2))))) + ((q11EdgeS005G030082P02LogUp - q11EdgeS005G030082P02LogDown) / q11EdgeS005G030082P02LogDown)) + ((q11EdgeS005G030082P02LogK : Rat) * L2.lo))) = q11EdgeS005G030082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082P02LogValue : QI := ⟨((-350148683247 : Rat) / 549755813888), ((-175074341623 : Rat) / 274877906944)⟩
theorem q11EdgeS005G030082P02LogValue_exact : logI q11EdgeS005G030082P02LogArgument = q11EdgeS005G030082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P02LogArgument q11EdgeS005G030082P02LogK q11EdgeS005G030082P02LogPositive q11EdgeS005G030082P02LogValue q11EdgeS005G030082P02LogK_exact q11EdgeS005G030082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P02LogArgument = N3.frac (289951757288944729080693973047498578195984521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (289951757288944729080693973047498578195984521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P02LogPositive.lo = N3.frac (-350148683247) (549755813888) := by simp only [q11EdgeS005G030082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P02LogPositive.hi = N3.frac (-175074341623) (274877906944) := by simp only [q11EdgeS005G030082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P02LogValue.lo = N3.frac (-350148683247) (549755813888) := by simp only [q11EdgeS005G030082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P02LogValue.hi = N3.frac (-175074341623) (274877906944) := by simp only [q11EdgeS005G030082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-350148683247 : Int) * 549755813888 = (-350148683247 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P02LogPositive.lo = q11EdgeS005G030082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-175074341623 : Int) * 274877906944 = (-175074341623 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P02LogPositive.hi = q11EdgeS005G030082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P02AtanMagnitude : Rat := ((12027751401192446073539 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082P02AtanReduced : Rat := ((12027751401192446073539 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082P02AtanRatio : Rat := ((11950743137794784294156 : Rat) / 84296937492877338220617)
def q11EdgeS005G030082P02AtanDown : Rat := ((155877324033 : Rat) / 1099511627776)
def q11EdgeS005G030082P02AtanUp : Rat := ((77938662017 : Rat) / 549755813888)
def q11EdgeS005G030082P02AtanIndex : Nat := 3
theorem q11EdgeS005G030082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P02AtanArgument = q11EdgeS005G030082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P02AtanArgument = N3.frac (-12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-12027751401192446073539 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P02AtanArgument) = N3.frac (12027751401192446073539) (12053420822325000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-12027751401192446073539) (12053420822325000000000))
  have hBridge8 : q11EdgeS005G030082P02AtanMagnitude = N3.frac (12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12027751401192446073539 : Int) * 12053420822325000000000 = (12027751401192446073539 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P02AtanArgument) = q11EdgeS005G030082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P02AtanMagnitude = q11EdgeS005G030082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P02AtanMagnitude = N3.frac (12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (12027751401192446073539 : Int) * 1 ≤ (1 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082P02AtanReduced = N3.frac (12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12027751401192446073539 : Int) * 12053420822325000000000 = (12027751401192446073539 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082P02AtanMagnitude = q11EdgeS005G030082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082P02AtanIndex_exact : atIdx q11EdgeS005G030082P02AtanReduced = q11EdgeS005G030082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P02AtanReduced = N3.frac (12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 12053420822325000000000 ≤ (12027751401192446073539 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 12053420822325000000000 ≤ (12027751401192446073539 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 12053420822325000000000 ≤ (12027751401192446073539 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G030082P02AtanIndex]
theorem q11EdgeS005G030082P02AtanRatio_exact : (q11EdgeS005G030082P02AtanReduced - (q11EdgeS005G030082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P02AtanReduced * ((q11EdgeS005G030082P02AtanIndex : Rat) / 4)) = q11EdgeS005G030082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P02AtanReduced = N3.frac (12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G030082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G030082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12027751401192446073539 : Int) * 4 - (3 : Int) * 12053420822325000000000) * (12053420822325000000000 : Int) = (2987685784448696073539 : Int) * 12053420822325000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P02AtanReduced - ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2987685784448696073539) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12027751401192446073539 : Int) * (3 : Int) * (16071227763100000000000 : Int) = (12027751401192446073539 : Int) * 12053420822325000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P02AtanReduced * ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12027751401192446073539) (16071227763100000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 16071227763100000000000 + (12027751401192446073539 : Int) * 1) * (16071227763100000000000 : Int) = (28098979164292446073539 : Int) * 1 * 16071227763100000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P02AtanReduced * ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28098979164292446073539) (16071227763100000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16071227763100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84296937492877338220617 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28098979164292446073539 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2987685784448696073539 : Int) * 16071227763100000000000 * (84296937492877338220617 : Int) = (11950743137794784294156 : Int) * 12053420822325000000000 * (28098979164292446073539 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P02AtanReduced - ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P02AtanReduced * ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11950743137794784294156) (84296937492877338220617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P02AtanRatio = N3.frac (11950743137794784294156) (84296937492877338220617) := by simp only [q11EdgeS005G030082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (84296937492877338220617 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (84296937492877338220617 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (11950743137794784294156 : Int) * 84296937492877338220617 = (11950743137794784294156 : Int) * 84296937492877338220617 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P02AtanReduced - ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P02AtanReduced * ((q11EdgeS005G030082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P02AtanDown_exact : rdn q11EdgeS005G030082P02AtanRatio = q11EdgeS005G030082P02AtanDown := by
  have hBridge1 : q11EdgeS005G030082P02AtanRatio = N3.frac (11950743137794784294156) (84296937492877338220617) := by simp only [q11EdgeS005G030082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (84296937492877338220617 : Nat) := by decide +kernel
  have hInt3 : (155877324033 : Int) * 84296937492877338220617 ≤ (11950743137794784294156 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (11950743137794784294156 : Int) * 1099511627776 < ((155877324033 : Int)+1) * 84296937492877338220617 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P02AtanRatio) = N3.frac (155877324033) 1099511627776 := root129_rdn_cert (155877324033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (155877324033 : Int) * 1099511627776 = (155877324033 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P02AtanRatio) = q11EdgeS005G030082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P02AtanUp_exact : rup q11EdgeS005G030082P02AtanRatio = q11EdgeS005G030082P02AtanUp := by
  have hBridge1 : q11EdgeS005G030082P02AtanRatio = N3.frac (11950743137794784294156) (84296937492877338220617) := by simp only [q11EdgeS005G030082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (84296937492877338220617 : Nat) := by decide +kernel
  have hInt3 : ((155877324034 : Int)-1) * 84296937492877338220617 < (11950743137794784294156 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (11950743137794784294156 : Int) * 1099511627776 ≤ (155877324034 : Int) * 84296937492877338220617 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P02AtanRatio) = N3.frac (155877324034) 1099511627776 := root129_rup_cert (155877324034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P02AtanUp = N3.frac (77938662017) (549755813888) := by simp only [q11EdgeS005G030082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (155877324034 : Int) * 549755813888 = (77938662017 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P02AtanRatio) = q11EdgeS005G030082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P02AtanH0 : Rat := ((987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G030082P02AtanH1 : Rat := ((812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G030082P02AtanH2 : Rat := ((134124138236094410127838326547003246352418430364299757499430889584317793757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G030082P02AtanH3 : Rat := ((15829338367700839875724461236168555326874873744391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G030082P02AtanH4 : Rat := ((13079504354431721007302135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P02AtanP1 : Rat := ((24297740147688879385089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082P02AtanP2 : Rat := ((590380176284612006192509891743366598755537921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082P02AtanP3 : Rat := ((14344904111710255173989639146786265301902994322408030742651901459969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082P02AtanP4 : Rat := ((348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082P02AtanP5 : Rat := ((8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082P02AtanP6 : Rat := ((205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082P02AtanH6_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 6 0 = q11EdgeS005G030082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P02AtanH5_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 5 1 = q11EdgeS005G030082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-24297740147688879385089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH6)) = q11EdgeS005G030082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P02AtanDown ^ 2) 5 0 q11EdgeS005G030082P02AtanH6 q11EdgeS005G030082P02AtanH5 q11EdgeS005G030082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99554bb27e922a30 : q11EdgeS005G030082P02AtanH4 = N3.frac (13079504354431721007302135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanH4_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 4 2 = q11EdgeS005G030082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH4 = N3.frac (13079504354431721007302135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99554bb27e922a30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24297740147688879385089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-24297740147688879385089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH5) = N3.frac (-24297740147688879385089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-24297740147688879385089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13079504354431721007302135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH5)) = N3.frac (13079504354431721007302135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13079504354431721007302135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13079504354431721007302135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH5)) = q11EdgeS005G030082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P02AtanDown ^ 2) 4 1 q11EdgeS005G030082P02AtanH5 q11EdgeS005G030082P02AtanH4 q11EdgeS005G030082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b4270a66a022d7f : q11EdgeS005G030082P02AtanH3 = N3.frac (15829338367700839875724461236168555326874873744391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanH3_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 3 3 = q11EdgeS005G030082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH3 = N3.frac (15829338367700839875724461236168555326874873744391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b4270a66a022d7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P02AtanH4 = N3.frac (13079504354431721007302135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99554bb27e922a30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24297740147688879385089 : Int) * (13079504354431721007302135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-35311377562727460645153131958651127048626318335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH4) = N3.frac (-35311377562727460645153131958651127048626318335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-35311377562727460645153131958651127048626318335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15829338367700839875724461236168555326874873744391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH4)) = N3.frac (15829338367700839875724461236168555326874873744391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15829338367700839875724461236168555326874873744391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15829338367700839875724461236168555326874873744391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH4)) = q11EdgeS005G030082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P02AtanDown ^ 2) 3 2 q11EdgeS005G030082P02AtanH4 q11EdgeS005G030082P02AtanH3 q11EdgeS005G030082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_723ef9244ee34ea1 : q11EdgeS005G030082P02AtanH2 = N3.frac (134124138236094410127838326547003246352418430364299757499430889584317793757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanH2_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 2 4 = q11EdgeS005G030082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH2 = N3.frac (134124138236094410127838326547003246352418430364299757499430889584317793757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_723ef9244ee34ea1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P02AtanH3 = N3.frac (15829338367700839875724461236168555326874873744391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b4270a66a022d7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-24297740147688879385089 : Int) * (15829338367700839875724461236168555326874873744391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-384617150368236650015116202040295873259565939024580455186557583042785799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH3) = N3.frac (-384617150368236650015116202040295873259565939024580455186557583042785799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-384617150368236650015116202040295873259565939024580455186557583042785799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134124138236094410127838326547003246352418430364299757499430889584317793757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH3)) = N3.frac (134124138236094410127838326547003246352418430364299757499430889584317793757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134124138236094410127838326547003246352418430364299757499430889584317793757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134124138236094410127838326547003246352418430364299757499430889584317793757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH3)) = q11EdgeS005G030082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P02AtanDown ^ 2) 2 3 q11EdgeS005G030082P02AtanH3 q11EdgeS005G030082P02AtanH2 q11EdgeS005G030082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1309b614122b0eb5 : q11EdgeS005G030082P02AtanH1 = N3.frac (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanH1_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 1 5 = q11EdgeS005G030082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH1 = N3.frac (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1309b614122b0eb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P02AtanH2 = N3.frac (134124138236094410127838326547003246352418430364299757499430889584317793757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_723ef9244ee34ea1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-24297740147688879385089 : Int) * (134124138236094410127838326547003246352418430364299757499430889584317793757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-3258913458393324267319133459620232101708994987008310843833675638709082366460221958859883283089373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH2) = N3.frac (-3258913458393324267319133459620232101708994987008310843833675638709082366460221958859883283089373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-3258913458393324267319133459620232101708994987008310843833675638709082366460221958859883283089373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH2)) = N3.frac (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH2)) = q11EdgeS005G030082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P02AtanDown ^ 2) 1 4 q11EdgeS005G030082P02AtanH2 q11EdgeS005G030082P02AtanH1 q11EdgeS005G030082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d9b24615b7d5f89 : q11EdgeS005G030082P02AtanH0 = N3.frac (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanH0_exact : hsum (-q11EdgeS005G030082P02AtanDown ^ 2) 0 6 = q11EdgeS005G030082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge8 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (-24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P02AtanH0 = N3.frac (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d9b24615b7d5f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P02AtanH1 = N3.frac (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1309b614122b0eb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-24297740147688879385089 : Int) * (812578268454370408920125956496416867816914256146286383898109992095427347326165945882260753621313641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-6581271872187755980112294141070432480076903127985262487202684371776513704810893349494120024502137309784084499325495899683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH1) = N3.frac (-6581271872187755980112294141070432480076903127985262487202684371776513704810893349494120024502137309784084499325495899683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-6581271872187755980112294141070432480076903127985262487202684371776513704810893349494120024502137309784084499325495899683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH1)) = N3.frac (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P02AtanDown ^ 2)) * q11EdgeS005G030082P02AtanH1)) = q11EdgeS005G030082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P02AtanDown ^ 2) 0 5 q11EdgeS005G030082P02AtanH1 q11EdgeS005G030082P02AtanH0 q11EdgeS005G030082P02AtanH1_exact hBridge33
theorem q11EdgeS005G030082P02AtanP0_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8defa0c183cce97e : q11EdgeS005G030082P02AtanP1 = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanP1_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP1 = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8defa0c183cce97e
  have hBridge2 : q11EdgeS005G030082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge10 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24297740147688879385089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P02AtanP0 * (q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24297740147688879385089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (24297740147688879385089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P02AtanP0 * (q11EdgeS005G030082P02AtanDown ^ 2)) = q11EdgeS005G030082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02AtanDown ^ 2) 0 q11EdgeS005G030082P02AtanP0 q11EdgeS005G030082P02AtanP1 q11EdgeS005G030082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc0e8ba0822928b3 : q11EdgeS005G030082P02AtanP2 = N3.frac (590380176284612006192509891743366598755537921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanP2_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP2 = N3.frac (590380176284612006192509891743366598755537921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc0e8ba0822928b3
  have hBridge2 : q11EdgeS005G030082P02AtanP1 = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8defa0c183cce97e
  have hBridge3 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge10 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24297740147688879385089 : Int) * (24297740147688879385089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (590380176284612006192509891743366598755537921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P02AtanP1 * (q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (590380176284612006192509891743366598755537921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590380176284612006192509891743366598755537921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (590380176284612006192509891743366598755537921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P02AtanP1 * (q11EdgeS005G030082P02AtanDown ^ 2)) = q11EdgeS005G030082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02AtanDown ^ 2) 1 q11EdgeS005G030082P02AtanP1 q11EdgeS005G030082P02AtanP2 q11EdgeS005G030082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91214ab7b5b65bd3 : q11EdgeS005G030082P02AtanP3 = N3.frac (14344904111710255173989639146786265301902994322408030742651901459969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanP3_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP3 = N3.frac (14344904111710255173989639146786265301902994322408030742651901459969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91214ab7b5b65bd3
  have hBridge2 : q11EdgeS005G030082P02AtanP2 = N3.frac (590380176284612006192509891743366598755537921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc0e8ba0822928b3
  have hBridge3 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge10 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (590380176284612006192509891743366598755537921 : Int) * (24297740147688879385089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14344904111710255173989639146786265301902994322408030742651901459969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P02AtanP2 * (q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (14344904111710255173989639146786265301902994322408030742651901459969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14344904111710255173989639146786265301902994322408030742651901459969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14344904111710255173989639146786265301902994322408030742651901459969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P02AtanP2 * (q11EdgeS005G030082P02AtanDown ^ 2)) = q11EdgeS005G030082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02AtanDown ^ 2) 2 q11EdgeS005G030082P02AtanP2 q11EdgeS005G030082P02AtanP3 q11EdgeS005G030082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_306b07756707764f : q11EdgeS005G030082P02AtanP4 = N3.frac (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanP4_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP4 = N3.frac (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_306b07756707764f
  have hBridge2 : q11EdgeS005G030082P02AtanP3 = N3.frac (14344904111710255173989639146786265301902994322408030742651901459969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91214ab7b5b65bd3
  have hBridge3 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge10 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14344904111710255173989639146786265301902994322408030742651901459969 : Int) * (24297740147688879385089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P02AtanP3 * (q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P02AtanP3 * (q11EdgeS005G030082P02AtanDown ^ 2)) = q11EdgeS005G030082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02AtanDown ^ 2) 3 q11EdgeS005G030082P02AtanP3 q11EdgeS005G030082P02AtanP4 q11EdgeS005G030082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_913d902e056b21f4 : q11EdgeS005G030082P02AtanP5 = N3.frac (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanP5_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP5 = N3.frac (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_913d902e056b21f4
  have hBridge2 : q11EdgeS005G030082P02AtanP4 = N3.frac (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_306b07756707764f
  have hBridge3 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge10 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348548752549849548696298153607304727776536585698772421961291633781530134558363066069002241 : Int) * (24297740147688879385089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P02AtanP4 * (q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P02AtanP4 * (q11EdgeS005G030082P02AtanDown ^ 2)) = q11EdgeS005G030082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02AtanDown ^ 2) 4 q11EdgeS005G030082P02AtanP4 q11EdgeS005G030082P02AtanP5 q11EdgeS005G030082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2aa783978d893d75 : q11EdgeS005G030082P02AtanP6 = N3.frac (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanP6_exact : (q11EdgeS005G030082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P02AtanP6 = N3.frac (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2aa783978d893d75
  have hBridge2 : q11EdgeS005G030082P02AtanP5 = N3.frac (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_913d902e056b21f4
  have hBridge3 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (155877324033 : Int) * (155877324033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24297740147688879385089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P02AtanDown ^ 2) = (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanDown) := pow_two q11EdgeS005G030082P02AtanDown
  have hBridge10 : (q11EdgeS005G030082P02AtanDown ^ 2) = N3.frac (24297740147688879385089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8468947018257356048497953535111550990226465190996711787063582107531551997588671043886897800914692371223842984449 : Int) * (24297740147688879385089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P02AtanP5 * (q11EdgeS005G030082P02AtanDown ^ 2)) = N3.frac (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P02AtanP5 * (q11EdgeS005G030082P02AtanDown ^ 2)) = q11EdgeS005G030082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P02AtanDown ^ 2) 5 q11EdgeS005G030082P02AtanP5 q11EdgeS005G030082P02AtanP6 q11EdgeS005G030082P02AtanP5_exact hBridge19
def q11EdgeS005G030082P02AtanSeries : QI := ⟨((2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303 : Rat) / (5005 * 2 ^ 520)), ((2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G030082P02AtanShifted : QI := ⟨((1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G030082P02AtanPositive : QI := ⟨((1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G030082P02AtanValue : QI := ⟨((-431191192375 : Rat) / 549755813888), ((-862382384747 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6346f21b25aaecd2 : q11EdgeS005G030082P02AtanSeries.lo = N3.frac (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d049f2e5475e9f6a : q11EdgeS005G030082P02AtanSeries.hi = N3.frac (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanSeries_exact : atser q11EdgeS005G030082P02AtanRatio = q11EdgeS005G030082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P02AtanRatio q11EdgeS005G030082P02AtanDown q11EdgeS005G030082P02AtanUp q11EdgeS005G030082P02AtanH0 q11EdgeS005G030082P02AtanP6 q11EdgeS005G030082P02AtanSeries
    q11EdgeS005G030082P02AtanDown_exact q11EdgeS005G030082P02AtanUp_exact q11EdgeS005G030082P02AtanH0_exact q11EdgeS005G030082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P02AtanDown = N3.frac (155877324033) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P02AtanUp = N3.frac (77938662017) (549755813888) := by simp only [q11EdgeS005G030082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P02AtanH0 = N3.frac (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d9b24615b7d5f89
  have hBridge7 : q11EdgeS005G030082P02AtanP6 = N3.frac (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2aa783978d893d75
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (155877324033 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (155877324033 : Int) * (987584931191272051037416587080089139136859827111265789952601167896372820771672966582919340988350927793038636710182289050077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (153942096329409922201015899151492016063760321204723135885229327959397143148800300119552098878343996049911669136161653780756520292600541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanH0) = N3.frac (153942096329409922201015899151492016063760321204723135885229327959397143148800300119552098878343996049911669136161653780756520292600541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (155877324033 : Int) * (205776273974161785051950452148460711712005726910347103323150791970693580788210297831191788944036440039998096829305044247505713709480961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) = N3.frac (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) / (13 : Rat)) = N3.frac (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((153942096329409922201015899151492016063760321204723135885229327959397143148800300119552098878343996049911669136161653780756520292600541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanH0) - ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) / (13 : Rat))) = N3.frac (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((153942096329409922201015899151492016063760321204723135885229327959397143148800300119552098878343996049911669136161653780756520292600541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (32075854936573801238108576368206471381702114869955883365205707110536377932276920141180119619798515067074558820164892272369850787911694182041235713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2419359474729288342990533744850593968191168074300435027957205802508976203658975855390413380577912215072701768493898935191221076620351204617683758172183853085313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanH0) + ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) / (13 : Rat))) = N3.frac (2419359474729288342990533744850593968191168074300435027957205802508976203658975855390413380577912215072701768493898935191221076620351204617683758172183853085313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((77938662017 : Int) * 1099511627776 - (155877324033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P02AtanUp - q11EdgeS005G030082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2419359474729288342990533744850593968191168074300435027957205802508976203658975855390413380577912215072701768493898935191221076620351204617683758172183853085313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanH0) + ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P02AtanUp - q11EdgeS005G030082P02AtanDown)) = N3.frac (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082P02AtanSeries.lo = N3.frac (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6346f21b25aaecd2
  have hBridge52 : q11EdgeS005G030082P02AtanSeries.hi = N3.frac (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d049f2e5475e9f6a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanH0) - ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) / (13 : Rat))) = q11EdgeS005G030082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanH0) + ((q11EdgeS005G030082P02AtanDown * q11EdgeS005G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P02AtanUp - q11EdgeS005G030082P02AtanDown)) = q11EdgeS005G030082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18f9bc69e282dd22 : q11EdgeS005G030082P02AtanShifted.lo = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c7882b51fbca087 : q11EdgeS005G030082P02AtanShifted.hi = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanShifted_exact : atanS q11EdgeS005G030082P02AtanReduced = q11EdgeS005G030082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P02AtanReduced q11EdgeS005G030082P02AtanRatio q11EdgeS005G030082P02AtanIndex q11EdgeS005G030082P02AtanSeries q11EdgeS005G030082P02AtanShifted
    q11EdgeS005G030082P02AtanIndex_exact q11EdgeS005G030082P02AtanRatio_exact q11EdgeS005G030082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P02AtanSeries.lo = N3.frac (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6346f21b25aaecd2
  have hBridge9 : q11EdgeS005G030082P02AtanSeries.hi = N3.frac (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d049f2e5475e9f6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2419359474704589934689371917897250364387649091336524399507339772317767809183862844382560152069203522965456911892251524899694109570626419510991753652012101586303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G030082P02AtanSeries.lo) = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2419359474744912694484865285968658862326282871660706761661243983119026284241900840943206307506614347118534545809553868981483716767942921735958596040141835416193 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G030082P02AtanSeries.hi) = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P02AtanShifted.lo = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18f9bc69e282dd22
  have hBridge21 : q11EdgeS005G030082P02AtanShifted.hi = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7882b51fbca087
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G030082P02AtanSeries.lo) = q11EdgeS005G030082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G030082P02AtanSeries.hi) = q11EdgeS005G030082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_89ef9bdeb47dad94 : q11EdgeS005G030082P02AtanPositive.lo = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1a659a9fdd88dbb : q11EdgeS005G030082P02AtanPositive.hi = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P02AtanPositive_exact : atanP q11EdgeS005G030082P02AtanMagnitude = q11EdgeS005G030082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P02AtanMagnitude q11EdgeS005G030082P02AtanReduced q11EdgeS005G030082P02AtanShifted q11EdgeS005G030082P02AtanPositive
    q11EdgeS005G030082P02AtanReduced_exact q11EdgeS005G030082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P02AtanMagnitude = N3.frac (12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (12027751401192446073539 : Int) * 1 ≤ (1 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P02AtanShifted.lo = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18f9bc69e282dd22
  have hBridge10 : q11EdgeS005G030082P02AtanShifted.hi = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7882b51fbca087
  have hBridge11 : q11EdgeS005G030082P02AtanPositive.lo = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89ef9bdeb47dad94
  have hBridge12 : q11EdgeS005G030082P02AtanPositive.hi = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1a659a9fdd88dbb
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G030082P02AtanShifted.lo = q11EdgeS005G030082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G030082P02AtanShifted.hi = q11EdgeS005G030082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G030082P02AtanValue_exact : atanI q11EdgeS005G030082P02AtanArgument = q11EdgeS005G030082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P02AtanArgument q11EdgeS005G030082P02AtanMagnitude q11EdgeS005G030082P02AtanPositive q11EdgeS005G030082P02AtanValue
    q11EdgeS005G030082P02AtanMagnitude_exact q11EdgeS005G030082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P02AtanArgument = N3.frac (-12027751401192446073539) (12053420822325000000000) := by simp only [q11EdgeS005G030082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-12027751401192446073539 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P02AtanPositive.lo = N3.frac (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89ef9bdeb47dad94
  have hBridge10 : q11EdgeS005G030082P02AtanPositive.hi = N3.frac (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1a659a9fdd88dbb
  have hBridge11 : (-q11EdgeS005G030082P02AtanPositive.hi) = N3.frac (-1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-862382384750 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 537910730660427680575109532425807441065173685672503112415069695034013463694731752497300655059437474300447043176696517570797367764912064214505226460184547571383878386697895936 rfl
  have hInt14 : (-1284996557412026464467619229429996522370547639838110128264982395923335218476070042915661195281004286623485891009558726353448279047680667426471807611438164456167235996352807089 : Int) * 1099511627776 < ((-862382384750 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1100421268591591325366491910836405934619255658372050814721317634698101501405807862221776026149677556353571742229147297969315869136303575008685701598298140428616121613302104063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P02AtanPositive.hi)) = N3.frac (-862382384750) 1099511627776 := root129_rdn_cert (-862382384750 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P02AtanPositive.lo) = N3.frac (-1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-862382384747 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1489394551489680143911526191028805791894766591664048158824423129709051092925042598753860270630704609955329646358499134761567524074496547894295665979771845049802289994293837823 rfl
  have hInt19 : (-1284996557408180986427622841546248911443883670123575030314989169620247307171114785369497829225147252090603740415032661089164117363971171589049938317929727801978034020931043151 : Int) * 1099511627776 ≤ (-862382384747 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148937447762338862030075252233407583789662752380505768311964200023063872175497015965216410578410420698689139047344680778545712826719091328895262078710842950197710005706162176 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P02AtanPositive.lo)) = N3.frac (-862382384747) 1099511627776 := root129_rup_cert (-862382384747 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P02AtanValue.lo = N3.frac (-431191192375) (549755813888) := by simp only [q11EdgeS005G030082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P02AtanValue.hi = N3.frac (-862382384747) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-862382384750 : Int) * 549755813888 = (-431191192375 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P02AtanPositive.hi)) = q11EdgeS005G030082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-862382384747 : Int) * 1099511627776 = (-862382384747 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P02AtanPositive.lo)) = q11EdgeS005G030082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P02 : EV := ⟨⟨((300744264223 : Rat) / 1099511627776), ((150372132113 : Rat) / 549755813888)⟩, ⟨((-350148683247 : Rat) / 1099511627776), ((-175074341623 : Rat) / 549755813888)⟩, ⟨((-431191192375 : Rat) / 549755813888), ((-862382384747 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082P02AtU_exact : edge q11EdgeS005G030082P02U q11EdgeS005G030082Y = q11EdgeS005G030082P02 := by
  refine q11Edge082_exact q11EdgeS005G030082P02U q11EdgeS005G030082Y q11EdgeS005G030082P02LogArgument q11EdgeS005G030082P02AtanArgument q11EdgeS005G030082P02LogValue q11EdgeS005G030082P02AtanValue q11EdgeS005G030082P02
    q11EdgeS005G030082P02LogArgument_exact q11EdgeS005G030082P02AtanArgument_exact q11EdgeS005G030082P02LogValue_exact q11EdgeS005G030082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P02U = N3.frac (-12027751401192446073539) (23413567211923171445000) := by simp only [q11EdgeS005G030082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-12027751401192446073539 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P02LogValue.lo = N3.frac (-350148683247) (549755813888) := by simp only [q11EdgeS005G030082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P02LogValue.hi = N3.frac (-175074341623) (274877906944) := by simp only [q11EdgeS005G030082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-350148683247 : Int) * (1099511627776 : Int) = (-350148683247 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) = N3.frac (-350148683247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-175074341623 : Int) * (549755813888 : Int) = (-175074341623 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) = N3.frac (-175074341623) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P02AtanValue.lo = N3.frac (-431191192375) (549755813888) := by simp only [q11EdgeS005G030082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P02AtanValue.hi = N3.frac (-862382384747) (1099511627776) := by simp only [q11EdgeS005G030082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-175074341623 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-724830155511 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) - (1 : Rat)) = N3.frac (-724830155511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-12027751401192446073539 : Int) * (-724830155511 : Int) * (12871744698612214095472136028160000 : Int) = (8718076918573968838321754712123429 : Int) * 23413567211923171445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) - (1 : Rat))) = N3.frac (8718076918573968838321754712123429) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-431191192375 : Int) * (40224202183163169048350425088 : Int) = (-16241652801799905530537109375 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.lo) = N3.frac (-16241652801799905530537109375) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8718076918573968838321754712123429 : Int) * 40224202183163169048350425088 + (-16241652801799905530537109375 : Int) * 12871744698612214095472136028160000) * (12871744698612214095472136028160000 : Int) = (3520748021997999068549879712123429 : Int) * 12871744698612214095472136028160000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.lo)) = N3.frac (3520748021997999068549879712123429) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-350148683247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1449660311023 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1449660311023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-12027751401192446073539 : Int) * (-1449660311023 : Int) * (25743489397224428190944272056320000 : Int) = (17436153837159965428044701870320397 : Int) * 23413567211923171445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) - (1 : Rat))) = N3.frac (17436153837159965428044701870320397) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-862382384747 : Int) * (80448404366326338096700850176 : Int) = (-32483305603486810240864921875 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.hi) = N3.frac (-32483305603486810240864921875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17436153837159965428044701870320397 : Int) * 80448404366326338096700850176 + (-32483305603486810240864921875 : Int) * 25743489397224428190944272056320000) * (25743489397224428190944272056320000 : Int) = (7041496044044186150967926870320397 : Int) * 25743489397224428190944272056320000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.hi)) = N3.frac (7041496044044186150967926870320397) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12871744698612214095472136028160000 : Nat) := by decide +kernel
  have hInt79 : (300744264223 : Int) * 12871744698612214095472136028160000 ≤ (3520748021997999068549879712123429 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3520748021997999068549879712123429 : Int) * 1099511627776 < ((300744264223 : Int)+1) * 12871744698612214095472136028160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.lo))) = N3.frac (300744264223) 1099511627776 := root129_rdn_cert (300744264223 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25743489397224428190944272056320000 : Nat) := by decide +kernel
  have hInt83 : ((300744264226 : Int)-1) * 25743489397224428190944272056320000 < (7041496044044186150967926870320397 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7041496044044186150967926870320397 : Int) * 1099511627776 ≤ (300744264226 : Int) * 25743489397224428190944272056320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.hi))) = N3.frac (300744264226) 1099511627776 := root129_rup_cert (300744264226 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P02.g.lo = N3.frac (300744264223) (1099511627776) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (300744264223 : Int) * 1099511627776 = (300744264223 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.lo))) = q11EdgeS005G030082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P02.g.hi = N3.frac (150372132113) (549755813888) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (300744264226 : Int) * 549755813888 = (150372132113 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P02AtanValue.hi))) = q11EdgeS005G030082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P02.l.lo = N3.frac (-350148683247) (1099511627776) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-350148683247 : Int) * 1099511627776 = (-350148683247 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.lo) = q11EdgeS005G030082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P02.l.hi = N3.frac (-175074341623) (549755813888) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-175074341623 : Int) * 549755813888 = (-175074341623 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P02LogValue.hi) = q11EdgeS005G030082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P02.a.lo = N3.frac (-431191192375) (549755813888) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-431191192375 : Int) * 549755813888 = (-431191192375 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P02AtanValue.lo = q11EdgeS005G030082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P02.a.hi = N3.frac (-862382384747) (1099511627776) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-862382384747 : Int) * 1099511627776 = (-862382384747 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P02AtanValue.hi = q11EdgeS005G030082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P02_exact : edge (q11EdgeS005G030082X - pinnedEdge 2) q11EdgeS005G030082Y = q11EdgeS005G030082P02 := by
  rw [q11EdgeS005G030082P02U_exact]
  exact q11EdgeS005G030082P02AtU_exact

end Li2Lean.P0.Q11Data
end
