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

def q11EdgeS005G030082F03U : Rat := ((81626517446500239706461 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082F03LogArgument : Rat := ((6808173303963865892387897335601132187445144521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082F03AtanArgument : Rat := ((27208839148833413235487 : Rat) / 4017806940775000000000)
theorem q11EdgeS005G030082F03U_exact : q11EdgeS005G030082X + frequencyEdge 3 = q11EdgeS005G030082F03U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 2 + (7 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (81626517446500239706461 : Int) * 23413567211923171445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X + frequencyEdge 3) = N3.frac (81626517446500239706461) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082F03U = N3.frac (81626517446500239706461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (81626517446500239706461 : Int) * 23413567211923171445000 = (81626517446500239706461 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X + frequencyEdge 3) = q11EdgeS005G030082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082F03LogArgument_exact : q11EdgeS005G030082F03U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082F03LogArgument := by
  have hBridge1 : q11EdgeS005G030082F03U = N3.frac (81626517446500239706461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81626517446500239706461 : Int) * (81626517446500239706461 : Int) * (548195129587243791871419225306863388025000000 : Int) = (6662888350443808013169491710601132187445144521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03U * q11EdgeS005G030082F03U) = N3.frac (6662888350443808013169491710601132187445144521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03U ^ 2) = (q11EdgeS005G030082F03U * q11EdgeS005G030082F03U) := pow_two q11EdgeS005G030082F03U
  have hBridge8 : (q11EdgeS005G030082F03U ^ 2) = N3.frac (6662888350443808013169491710601132187445144521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6662888350443808013169491710601132187445144521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (6808173303963865892387897335601132187445144521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082F03U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (6808173303963865892387897335601132187445144521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082F03LogArgument = N3.frac (6808173303963865892387897335601132187445144521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6808173303963865892387897335601132187445144521 : Int) * 548195129587243791871419225306863388025000000 = (6808173303963865892387897335601132187445144521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082F03U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082F03AtanArgument_exact : q11EdgeS005G030082F03U / q11EdgeS005G030082Y = q11EdgeS005G030082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G030082F03U = N3.frac (81626517446500239706461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81626517446500239706461 : Int) * 4682713442384634289 * (4017806940775000000000 : Int) = (27208839148833413235487 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03U / q11EdgeS005G030082Y) = N3.frac (27208839148833413235487) (4017806940775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082F03AtanArgument = N3.frac (27208839148833413235487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27208839148833413235487 : Int) * 4017806940775000000000 = (27208839148833413235487 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F03U / q11EdgeS005G030082Y) = q11EdgeS005G030082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082F03LogK : Int := 4
def q11EdgeS005G030082F03LogDown : Rat := ((853444479393 : Rat) / 1099511627776)
def q11EdgeS005G030082F03LogUp : Rat := ((426722239697 : Rat) / 549755813888)
def q11EdgeS005G030082F03LogY : Rat := ((-246067148383 : Rat) / 1952956107169)
theorem q11EdgeS005G030082F03LogK_exact : logRed q11EdgeS005G030082F03LogArgument = q11EdgeS005G030082F03LogK := by
  have hBridge1 : q11EdgeS005G030082F03LogArgument = N3.frac (6808173303963865892387897335601132187445144521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (89830248382386029928077113576856888882437881 : Int) * 6808173303963865892387897335601132187445144521 + (-1115624466393717764988446421372849114241711634 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082F03LogArgument.num = (6808173303963865892387897335601132187445144521 : Int) ∧ q11EdgeS005G030082F03LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (89830248382386029928077113576856888882437881) (-1115624466393717764988446421372849114241711634) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 6808173303963865892387897335601132187445144521 := by decide +kernel
  have hInt6 : (6808173303963865892387897335601132187445144521 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6808173303963865892387897335601132187445144521 = 152 := N3.log2 hInt5 hInt6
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
  have hInt21 : (6808173303963865892387897335601132187445144521 : Int) * 1 * (8771122073395900669942707604909814208400000000 : Int) = (6808173303963865892387897335601132187445144521 : Int) * 548195129587243791871419225306863388025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F03LogArgument / pow2z (4 : Int)) = N3.frac (6808173303963865892387897335601132187445144521) (8771122073395900669942707604909814208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (6808173303963865892387897335601132187445144521 : Int) * 3 ≤ (4 : Int) * 8771122073395900669942707604909814208400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8771122073395900669942707604909814208400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8771122073395900669942707604909814208400000000 ≤ (6808173303963865892387897335601132187445144521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6808173303963865892387897335601132187445144521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G030082F03LogDown_exact : rdn (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK) = q11EdgeS005G030082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogArgument = N3.frac (6808173303963865892387897335601132187445144521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8771122073395900669942707604909814208400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6808173303963865892387897335601132187445144521 : Int) * 1 * (8771122073395900669942707604909814208400000000 : Int) = (6808173303963865892387897335601132187445144521 : Int) * 548195129587243791871419225306863388025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK) = N3.frac (6808173303963865892387897335601132187445144521) (8771122073395900669942707604909814208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8771122073395900669942707604909814208400000000 : Nat) := by decide +kernel
  have hInt17 : (853444479393 : Int) * 8771122073395900669942707604909814208400000000 ≤ (6808173303963865892387897335601132187445144521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6808173303963865892387897335601132187445144521 : Int) * 1099511627776 < ((853444479393 : Int)+1) * 8771122073395900669942707604909814208400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK)) = N3.frac (853444479393) 1099511627776 := root129_rdn_cert (853444479393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F03LogDown = N3.frac (853444479393) (1099511627776) := by simp only [q11EdgeS005G030082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (853444479393 : Int) * 1099511627776 = (853444479393 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK)) = q11EdgeS005G030082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F03LogUp_exact : rup (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK) = q11EdgeS005G030082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogArgument = N3.frac (6808173303963865892387897335601132187445144521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8771122073395900669942707604909814208400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6808173303963865892387897335601132187445144521 : Int) * 1 * (8771122073395900669942707604909814208400000000 : Int) = (6808173303963865892387897335601132187445144521 : Int) * 548195129587243791871419225306863388025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK) = N3.frac (6808173303963865892387897335601132187445144521) (8771122073395900669942707604909814208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8771122073395900669942707604909814208400000000 : Nat) := by decide +kernel
  have hInt17 : ((853444479394 : Int)-1) * 8771122073395900669942707604909814208400000000 < (6808173303963865892387897335601132187445144521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6808173303963865892387897335601132187445144521 : Int) * 1099511627776 ≤ (853444479394 : Int) * 8771122073395900669942707604909814208400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK)) = N3.frac (853444479394) 1099511627776 := root129_rup_cert (853444479394 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F03LogUp = N3.frac (426722239697) (549755813888) := by simp only [q11EdgeS005G030082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (853444479394 : Int) * 549755813888 = (426722239697 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082F03LogArgument / pow2z q11EdgeS005G030082F03LogK)) = q11EdgeS005G030082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F03LogY_exact : logCoordinate q11EdgeS005G030082F03LogDown = q11EdgeS005G030082F03LogY := by
  have hBridge1 : q11EdgeS005G030082F03LogDown = N3.frac (853444479393) (1099511627776) := by simp only [q11EdgeS005G030082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((853444479393 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-246067148383 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082F03LogDown - (1 : Rat)) = N3.frac (-246067148383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((853444479393 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1952956107169 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F03LogDown + (1 : Rat)) = N3.frac (1952956107169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-246067148383 : Int) * 1099511627776 * (1952956107169 : Int) = (-246067148383 : Int) * 1099511627776 * (1952956107169 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082F03LogDown - (1 : Rat)) / (q11EdgeS005G030082F03LogDown + (1 : Rat))) = N3.frac (-246067148383) (1952956107169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082F03LogDown = ((q11EdgeS005G030082F03LogDown - (1 : Rat)) / (q11EdgeS005G030082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082F03LogDown = N3.frac (-246067148383) (1952956107169) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-246067148383 : Int) * 1952956107169 = (-246067148383 : Int) * 1952956107169 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082F03LogDown = q11EdgeS005G030082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082F03LogH0 : Rat := ((401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604 : Rat) / 399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495)
def q11EdgeS005G030082F03LogH1 : Rat := ((35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781 : Rat) / 104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295)
def q11EdgeS005G030082F03LogH2 : Rat := ((5555817436674261510353045721354214152054784022766860670936407427209626877344 : Rat) / 27463766278949134681082861266346481087198403259624170318063576851052334338095)
def q11EdgeS005G030082F03LogH3 : Rat := ((1458154432035966588313747599148342521786346233895535 : Rat) / 10080989560449683122426928991317537482646684508025653)
def q11EdgeS005G030082F03LogH4 : Rat := ((42499354495435712800772372 : Rat) / 377589718096340766706261539)
def q11EdgeS005G030082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F03LogP1 : Rat := ((60549041513341339514689 : Rat) / 3814037556528694613194561)
def q11EdgeS005G030082F03LogP2 : Rat := ((3666186428184332890058979581233202122046766721 : Rat) / 14546882482611375357037415571886778474237639982721)
def q11EdgeS005G030082F03LogP3 : Rat := ((221984074235781779672548258222634463904574072381728777172907735864769 : Rat) / 55482356119089160971884568214841375933734147999240748117300155254651180481)
def q11EdgeS005G030082F03LogP4 : Rat := ((13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841 : Rat) / 211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841)
def q11EdgeS005G030082F03LogP5 : Rat := ((813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449 : Rat) / 807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801)
def q11EdgeS005G030082F03LogP6 : Rat := ((49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361 : Rat) / 3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361)
theorem q11EdgeS005G030082F03LogH6_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 6 0 = q11EdgeS005G030082F03LogH6 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082F03LogH5_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 5 1 = q11EdgeS005G030082F03LogH5 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60549041513341339514689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3814037556528694613194561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH6)) = q11EdgeS005G030082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 5 0 q11EdgeS005G030082F03LogH6 q11EdgeS005G030082F03LogH5 q11EdgeS005G030082F03LogH6_exact hBridge32
theorem q11EdgeS005G030082F03LogH4_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 4 2 = q11EdgeS005G030082F03LogH4 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH4 = N3.frac (42499354495435712800772372) (377589718096340766706261539) := by simp only [q11EdgeS005G030082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41954413121815640745140171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60549041513341339514689 : Int) * (1 : Int) * (41954413121815640745140171 : Int) = (60549041513341339514689 : Int) * 3814037556528694613194561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH5) = N3.frac (60549041513341339514689) (41954413121815640745140171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41954413121815640745140171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (377589718096340766706261539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41954413121815640745140171 + (60549041513341339514689 : Int) * 9) * (377589718096340766706261539 : Int) = (42499354495435712800772372 : Int) * 9 * 41954413121815640745140171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH5)) = N3.frac (42499354495435712800772372) (377589718096340766706261539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377589718096340766706261539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (377589718096340766706261539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42499354495435712800772372 : Int) * 377589718096340766706261539 = (42499354495435712800772372 : Int) * 377589718096340766706261539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH5)) = q11EdgeS005G030082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 4 1 q11EdgeS005G030082F03LogH5 q11EdgeS005G030082F03LogH4 q11EdgeS005G030082F03LogH5_exact hBridge32
theorem q11EdgeS005G030082F03LogH3_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 3 3 = q11EdgeS005G030082F03LogH3 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH3 = N3.frac (1458154432035966588313747599148342521786346233895535) (10080989560449683122426928991317537482646684508025653) := by simp only [q11EdgeS005G030082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F03LogH4 = N3.frac (42499354495435712800772372) (377589718096340766706261539) := by simp only [q11EdgeS005G030082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (377589718096340766706261539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1440141365778526160346704141616791068949526358289379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60549041513341339514689 : Int) * (42499354495435712800772372 : Int) * (1440141365778526160346704141616791068949526358289379 : Int) = (2573295179634346852434779647364493262402839372308 : Int) * 3814037556528694613194561 * 377589718096340766706261539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH4) = N3.frac (2573295179634346852434779647364493262402839372308) (1440141365778526160346704141616791068949526358289379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1440141365778526160346704141616791068949526358289379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10080989560449683122426928991317537482646684508025653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1440141365778526160346704141616791068949526358289379 + (2573295179634346852434779647364493262402839372308 : Int) * 7) * (10080989560449683122426928991317537482646684508025653 : Int) = (1458154432035966588313747599148342521786346233895535 : Int) * 7 * 1440141365778526160346704141616791068949526358289379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH4)) = N3.frac (1458154432035966588313747599148342521786346233895535) (10080989560449683122426928991317537482646684508025653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10080989560449683122426928991317537482646684508025653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10080989560449683122426928991317537482646684508025653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1458154432035966588313747599148342521786346233895535 : Int) * 10080989560449683122426928991317537482646684508025653 = (1458154432035966588313747599148342521786346233895535 : Int) * 10080989560449683122426928991317537482646684508025653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH4)) = q11EdgeS005G030082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 3 2 q11EdgeS005G030082F03LogH4 q11EdgeS005G030082F03LogH3 q11EdgeS005G030082F03LogH4_exact hBridge32
theorem q11EdgeS005G030082F03LogH2_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 2 4 = q11EdgeS005G030082F03LogH2 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH2 = N3.frac (5555817436674261510353045721354214152054784022766860670936407427209626877344) (27463766278949134681082861266346481087198403259624170318063576851052334338095) := by simp only [q11EdgeS005G030082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F03LogH3 = N3.frac (1458154432035966588313747599148342521786346233895535) (10080989560449683122426928991317537482646684508025653) := by simp only [q11EdgeS005G030082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10080989560449683122426928991317537482646684508025653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5492753255789826936216572253269296217439680651924834063612715370210466867619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60549041513341339514689 : Int) * (1458154432035966588313747599148342521786346233895535 : Int) * (5492753255789826936216572253269296217439680651924834063612715370210466867619 : Int) = (12612836176886914827294693616983586923020674168405321464738411399832001945 : Int) * 3814037556528694613194561 * 10080989560449683122426928991317537482646684508025653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH3) = N3.frac (12612836176886914827294693616983586923020674168405321464738411399832001945) (5492753255789826936216572253269296217439680651924834063612715370210466867619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5492753255789826936216572253269296217439680651924834063612715370210466867619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27463766278949134681082861266346481087198403259624170318063576851052334338095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5492753255789826936216572253269296217439680651924834063612715370210466867619 + (12612836176886914827294693616983586923020674168405321464738411399832001945 : Int) * 5) * (27463766278949134681082861266346481087198403259624170318063576851052334338095 : Int) = (5555817436674261510353045721354214152054784022766860670936407427209626877344 : Int) * 5 * 5492753255789826936216572253269296217439680651924834063612715370210466867619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH3)) = N3.frac (5555817436674261510353045721354214152054784022766860670936407427209626877344) (27463766278949134681082861266346481087198403259624170318063576851052334338095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27463766278949134681082861266346481087198403259624170318063576851052334338095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27463766278949134681082861266346481087198403259624170318063576851052334338095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5555817436674261510353045721354214152054784022766860670936407427209626877344 : Int) * 27463766278949134681082861266346481087198403259624170318063576851052334338095 = (5555817436674261510353045721354214152054784022766860670936407427209626877344 : Int) * 27463766278949134681082861266346481087198403259624170318063576851052334338095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH3)) = q11EdgeS005G030082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 2 3 q11EdgeS005G030082F03LogH3 q11EdgeS005G030082F03LogH2 q11EdgeS005G030082F03LogH3_exact hBridge32
theorem q11EdgeS005G030082F03LogH1_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 1 5 = q11EdgeS005G030082F03LogH1 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH1 = N3.frac (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781) (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295) := by simp only [q11EdgeS005G030082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F03LogH2 = N3.frac (5555817436674261510353045721354214152054784022766860670936407427209626877344) (27463766278949134681082861266346481087198403259624170318063576851052334338095) := by simp only [q11EdgeS005G030082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27463766278949134681082861266346481087198403259624170318063576851052334338095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60549041513341339514689 : Int) * (5555817436674261510353045721354214152054784022766860670936407427209626877344 : Int) * (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) = (336399420613735528876519721082384724045837287427287139515687517241606737787927324313253371489306016 : Int) * 3814037556528694613194561 * 27463766278949134681082861266346481087198403259624170318063576851052334338095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH2) = N3.frac (336399420613735528876519721082384724045837287427287139515687517241606737787927324313253371489306016) (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 + (336399420613735528876519721082384724045837287427287139515687517241606737787927324313253371489306016 : Int) * 3) * (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) = (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781 : Int) * 3 * 104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH2)) = N3.frac (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781) (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781 : Int) * 104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 = (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781 : Int) * 104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH2)) = q11EdgeS005G030082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 1 4 q11EdgeS005G030082F03LogH2 q11EdgeS005G030082F03LogH1 q11EdgeS005G030082F03LogH2_exact hBridge32
theorem q11EdgeS005G030082F03LogH0_exact : hsum (q11EdgeS005G030082F03LogY ^ 2) 0 6 = q11EdgeS005G030082F03LogH0 := by
  have hBridge1 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge8 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F03LogH0 = N3.frac (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604) (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495) := by simp only [q11EdgeS005G030082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F03LogH1 = N3.frac (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781) (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295) := by simp only [q11EdgeS005G030082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60549041513341339514689 : Int) * (35252344764493174587898838472976318765995279343623694076451119215227029791414051196701033505952339781 : Int) * (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) = (2134495686587918454781404848357610990724761640228077036492668511280790637656373593768514423536449484453996828506610568543109 : Int) * 3814037556528694613194561 * 104747836031638317177066956255681802125848326168589220810806295093956269160878371617163340403389101295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH1) = N3.frac (2134495686587918454781404848357610990724761640228077036492668511280790637656373593768514423536449484453996828506610568543109) (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 + (2134495686587918454781404848357610990724761640228077036492668511280790637656373593768514423536449484453996828506610568543109 : Int) * 1) * (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) = (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604 : Int) * 1 * 399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH1)) = N3.frac (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604) (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604 : Int) * 399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 = (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604 : Int) * 399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F03LogY ^ 2) * q11EdgeS005G030082F03LogH1)) = q11EdgeS005G030082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 0 5 q11EdgeS005G030082F03LogH1 q11EdgeS005G030082F03LogH0 q11EdgeS005G030082F03LogH1_exact hBridge32
theorem q11EdgeS005G030082F03LogP0_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F03LogP0 := by
  have hBridge1 : q11EdgeS005G030082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082F03LogP1_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F03LogP1 := by
  have hBridge1 : q11EdgeS005G030082F03LogP1 = N3.frac (60549041513341339514689) (3814037556528694613194561) := by simp only [q11EdgeS005G030082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge10 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (60549041513341339514689 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1 * 3814037556528694613194561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogP0 * (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60549041513341339514689 : Int) * 3814037556528694613194561 = (60549041513341339514689 : Int) * 3814037556528694613194561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F03LogP0 * (q11EdgeS005G030082F03LogY ^ 2)) = q11EdgeS005G030082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 0 q11EdgeS005G030082F03LogP0 q11EdgeS005G030082F03LogP1 q11EdgeS005G030082F03LogP0_exact hBridge19
theorem q11EdgeS005G030082F03LogP2_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F03LogP2 := by
  have hBridge1 : q11EdgeS005G030082F03LogP2 = N3.frac (3666186428184332890058979581233202122046766721) (14546882482611375357037415571886778474237639982721) := by simp only [q11EdgeS005G030082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F03LogP1 = N3.frac (60549041513341339514689) (3814037556528694613194561) := by simp only [q11EdgeS005G030082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge10 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge9.trans hBridge8
  have hInt11 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14546882482611375357037415571886778474237639982721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60549041513341339514689 : Int) * (60549041513341339514689 : Int) * (14546882482611375357037415571886778474237639982721 : Int) = (3666186428184332890058979581233202122046766721 : Int) * 3814037556528694613194561 * 3814037556528694613194561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogP1 * (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (3666186428184332890058979581233202122046766721) (14546882482611375357037415571886778474237639982721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14546882482611375357037415571886778474237639982721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14546882482611375357037415571886778474237639982721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3666186428184332890058979581233202122046766721 : Int) * 14546882482611375357037415571886778474237639982721 = (3666186428184332890058979581233202122046766721 : Int) * 14546882482611375357037415571886778474237639982721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F03LogP1 * (q11EdgeS005G030082F03LogY ^ 2)) = q11EdgeS005G030082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 1 q11EdgeS005G030082F03LogP1 q11EdgeS005G030082F03LogP2 q11EdgeS005G030082F03LogP1_exact hBridge19
theorem q11EdgeS005G030082F03LogP3_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F03LogP3 := by
  have hBridge1 : q11EdgeS005G030082F03LogP3 = N3.frac (221984074235781779672548258222634463904574072381728777172907735864769) (55482356119089160971884568214841375933734147999240748117300155254651180481) := by simp only [q11EdgeS005G030082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F03LogP2 = N3.frac (3666186428184332890058979581233202122046766721) (14546882482611375357037415571886778474237639982721) := by simp only [q11EdgeS005G030082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge10 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge9.trans hBridge8
  have hInt11 : (14546882482611375357037415571886778474237639982721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55482356119089160971884568214841375933734147999240748117300155254651180481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3666186428184332890058979581233202122046766721 : Int) * (60549041513341339514689 : Int) * (55482356119089160971884568214841375933734147999240748117300155254651180481 : Int) = (221984074235781779672548258222634463904574072381728777172907735864769 : Int) * 14546882482611375357037415571886778474237639982721 * 3814037556528694613194561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogP2 * (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (221984074235781779672548258222634463904574072381728777172907735864769) (55482356119089160971884568214841375933734147999240748117300155254651180481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55482356119089160971884568214841375933734147999240748117300155254651180481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55482356119089160971884568214841375933734147999240748117300155254651180481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (221984074235781779672548258222634463904574072381728777172907735864769 : Int) * 55482356119089160971884568214841375933734147999240748117300155254651180481 = (221984074235781779672548258222634463904574072381728777172907735864769 : Int) * 55482356119089160971884568214841375933734147999240748117300155254651180481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F03LogP2 * (q11EdgeS005G030082F03LogY ^ 2)) = q11EdgeS005G030082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 2 q11EdgeS005G030082F03LogP2 q11EdgeS005G030082F03LogP3 q11EdgeS005G030082F03LogP2_exact hBridge19
theorem q11EdgeS005G030082F03LogP4_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F03LogP4 := by
  have hBridge1 : q11EdgeS005G030082F03LogP4 = N3.frac (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841) (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841) := by simp only [q11EdgeS005G030082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F03LogP3 = N3.frac (221984074235781779672548258222634463904574072381728777172907735864769) (55482356119089160971884568214841375933734147999240748117300155254651180481) := by simp only [q11EdgeS005G030082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge10 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge9.trans hBridge8
  have hInt11 : (55482356119089160971884568214841375933734147999240748117300155254651180481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (221984074235781779672548258222634463904574072381728777172907735864769 : Int) * (60549041513341339514689 : Int) * (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 : Int) = (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841 : Int) * 55482356119089160971884568214841375933734147999240748117300155254651180481 * 3814037556528694613194561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogP3 * (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841) (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841 : Int) * 211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 = (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841 : Int) * 211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F03LogP3 * (q11EdgeS005G030082F03LogY ^ 2)) = q11EdgeS005G030082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 3 q11EdgeS005G030082F03LogP3 q11EdgeS005G030082F03LogP4 q11EdgeS005G030082F03LogP3_exact hBridge19
theorem q11EdgeS005G030082F03LogP5_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F03LogP5 := by
  have hBridge1 : q11EdgeS005G030082F03LogP5 = N3.frac (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449) (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801) := by simp only [q11EdgeS005G030082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F03LogP4 = N3.frac (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841) (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841) := by simp only [q11EdgeS005G030082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge10 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge9.trans hBridge8
  have hInt11 : (211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13440922926202996663570472734850074098980201880848995513623148936945762883154551050193091841 : Int) * (60549041513341339514689 : Int) * (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 : Int) = (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449 : Int) * 211611789962905691266801931829660206314845103370887314769305646654457109415915902256895637178563841 * 3814037556528694613194561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogP4 * (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449) (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449 : Int) * 807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 = (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449 : Int) * 807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F03LogP4 * (q11EdgeS005G030082F03LogY ^ 2)) = q11EdgeS005G030082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 4 q11EdgeS005G030082F03LogP4 q11EdgeS005G030082F03LogP5 q11EdgeS005G030082F03LogP4_exact hBridge19
theorem q11EdgeS005G030082F03LogP6_exact : (q11EdgeS005G030082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F03LogP6 := by
  have hBridge1 : q11EdgeS005G030082F03LogP6 = N3.frac (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361) (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361) := by simp only [q11EdgeS005G030082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F03LogP5 = N3.frac (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449) (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801) := by simp only [q11EdgeS005G030082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge10 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge9.trans hBridge8
  have hInt11 : (807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (813835000236286598556131433066112409819542345518768100098547043152824080187752512897470108415385180681747345552449 : Int) * (60549041513341339514689 : Int) * (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 : Int) = (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361 : Int) * 807095314322784166819570894278448042898422419937104123056564054888475610089028297451909263820917647056125689878387092468801 * 3814037556528694613194561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F03LogP5 * (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361) (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361 : Int) * 3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 = (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361 : Int) * 3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F03LogP5 * (q11EdgeS005G030082F03LogY ^ 2)) = q11EdgeS005G030082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03LogY ^ 2) 5 q11EdgeS005G030082F03LogP5 q11EdgeS005G030082F03LogP6 q11EdgeS005G030082F03LogP5_exact hBridge19
def q11EdgeS005G030082F03LogPositive : QI := ⟨((692485569593 : Rat) / 274877906944), ((173121392399 : Rat) / 68719476736)⟩
theorem q11EdgeS005G030082F03LogPositive_exact : logPos q11EdgeS005G030082F03LogArgument q11EdgeS005G030082F03LogK = q11EdgeS005G030082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082F03LogArgument q11EdgeS005G030082F03LogK q11EdgeS005G030082F03LogDown q11EdgeS005G030082F03LogUp q11EdgeS005G030082F03LogY q11EdgeS005G030082F03LogH0 q11EdgeS005G030082F03LogP6 q11EdgeS005G030082F03LogPositive
    q11EdgeS005G030082F03LogDown_exact q11EdgeS005G030082F03LogUp_exact q11EdgeS005G030082F03LogY_exact q11EdgeS005G030082F03LogH0_exact q11EdgeS005G030082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F03LogDown = N3.frac (853444479393) (1099511627776) := by simp only [q11EdgeS005G030082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F03LogUp = N3.frac (426722239697) (549755813888) := by simp only [q11EdgeS005G030082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F03LogY = N3.frac (-246067148383) (1952956107169) := by simp only [q11EdgeS005G030082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082F03LogH0 = N3.frac (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604) (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495) := by simp only [q11EdgeS005G030082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F03LogP6 = N3.frac (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361) (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361) := by simp only [q11EdgeS005G030082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (853444479393 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1952956107169 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-246067148383 : Int) * 1 < (0 : Int) * 1952956107169 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082F03LogY) = N3.frac (246067148383) (1952956107169) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-246067148383) (1952956107169))
  have hInt18 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-246067148383 : Int) * (401646676276366081030468997516189392225443859509094617949491875681076217631725380832463600014890684777236213318308221340599604 : Int) * (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) = (-98832052288835338376952616355897433621468880765860590892964312572668370829118170133609004728310467140604662603237189911146129939659040332 : Int) * 1952956107169 * 399512180589778162575687592667831781234719097868866540912999207169795426994069007238695085591354235292782216489801610772056495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0) = N3.frac (-98832052288835338376952616355897433621468880765860590892964312572668370829118170133609004728310467140604662603237189911146129939659040332) (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-98832052288835338376952616355897433621468880765860590892964312572668370829118170133609004728310467140604662603237189911146129939659040332 : Int) * (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) = (-197664104577670676753905232711794867242937761531721181785928625145336741658236340267218009456620934281209325206474379822292259879318080664 : Int) * 1 * 780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) = N3.frac (-197664104577670676753905232711794867242937761531721181785928625145336741658236340267218009456620934281209325206474379822292259879318080664) (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6011768849602640834031326497068438515996199718413138841485024781967014747799263995336844067389021257829736454139491506006653669776919342650511836154195172767009 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (246067148383 : Int) * (49276929214317076108958344269282885647176023214697002075774525364072520255258088649590065769873830613006517459627700636906723924255423361 : Int) * (6011768849602640834031326497068438515996199718413138841485024781967014747799263995336844067389021257829736454139491506006653669776919342650511836154195172767009 : Int) = (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * 1952956107169 * 3078291840525430463749039470191662042066472737835016252513711530789768793864547959947435450559209453182672096046047962600150523555772830366835391361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) = N3.frac (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263) (6011768849602640834031326497068438515996199718413138841485024781967014747799263995336844067389021257829736454139491506006653669776919342650511836154195172767009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1952956107169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-246067148383 : Int) * (-246067148383 : Int) * (3814037556528694613194561 : Int) = (60549041513341339514689 : Int) * 1952956107169 * 1952956107169 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) = N3.frac (60549041513341339514689) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082F03LogY ^ 2) = (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogY) := pow_two q11EdgeS005G030082F03LogY
  have hBridge39 : (q11EdgeS005G030082F03LogY ^ 2) = N3.frac (60549041513341339514689) (3814037556528694613194561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3814037556528694613194561 - (60549041513341339514689 : Int) * 1) * (3814037556528694613194561 : Int) = (3753488515015353273679872 : Int) * 1 * 3814037556528694613194561 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2)) = N3.frac (3753488515015353273679872) (3814037556528694613194561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6011768849602640834031326497068438515996199718413138841485024781967014747799263995336844067389021257829736454139491506006653669776919342650511836154195172767009 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3814037556528694613194561 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5916330135051937895593200762522308168554910138526881572762540592903988295359919485980407338217815953499806636166163334136326168948918307377364386491961356320768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3753488515015353273679872 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * 3814037556528694613194561 * (5916330135051937895593200762522308168554910138526881572762540592903988295359919485980407338217815953499806636166163334136326168948918307377364386491961356320768 : Int) = (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * 6011768849602640834031326497068438515996199718413138841485024781967014747799263995336844067389021257829736454139491506006653669776919342650511836154195172767009 * (3753488515015353273679872 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))) = N3.frac (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263) (5916330135051937895593200762522308168554910138526881572762540592903988295359919485980407338217815953499806636166163334136326168948918307377364386491961356320768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5916330135051937895593200762522308168554910138526881572762540592903988295359919485980407338217815953499806636166163334136326168948918307377364386491961356320768 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * (2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 : Int) = (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * 1 * 5916330135051937895593200762522308168554910138526881572762540592903988295359919485980407338217815953499806636166163334136326168948918307377364386491961356320768 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2)))) = N3.frac (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263) (2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G030082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G030082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G030082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G030082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((426722239697 : Int) * 1099511627776 - (853444479393 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082F03LogUp - q11EdgeS005G030082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (853444479393 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (853444479393 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (853444479393 : Int) = (1 : Int) * 1099511627776 * (853444479393 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F03LogUp - q11EdgeS005G030082F03LogDown) / q11EdgeS005G030082F03LogDown) = N3.frac (1) (853444479393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-197664104577670676753905232711794867242937761531721181785928625145336741658236340267218009456620934281209325206474379822292259879318080664 : Int) * 2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 - (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * 780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655) * (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 : Int) = (-3747120941288306974043627061580891606239531572203878118318707430515662722809265393406513724425468010357607061306973391071041990032436555818198729165536314488411 : Int) * 780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 * 2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) = N3.frac (-3747120941288306974043627061580891606239531572203878118318707430515662722809265393406513724425468010357607061306973391071041990032436555818198729165536314488411) (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3747120941288306974043627061580891606239531572203878118318707430515662722809265393406513724425468010357607061306973391071041990032436555818198729165536314488411 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920) * (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 : Int) = (3553557832950840488954522697326184344513703980693278552813066590679166428719954584133504878284402211656297414491246126467342654535892628058347441391614618806907741053084780181 : Int) * 14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogK : Rat) * L2.lo)) = N3.frac (3553557832950840488954522697326184344513703980693278552813066590679166428719954584133504878284402211656297414491246126467342654535892628058347441391614618806907741053084780181) (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (448206828413025598151000057766841527920826525645975876724434893401817295103024203483364192289228481325742926982285101070933800677948356619497302006966769418240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-197664104577670676753905232711794867242937761531721181785928625145336741658236340267218009456620934281209325206474379822292259879318080664 : Int) * 2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 + (12125433452837947574913757174875629531546083489290699876164869142412629938823365135699646805918273008639282581484289624558830442000175312963671575263 : Int) * 780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655) * (448206828413025598151000057766841527920826525645975876724434893401817295103024203483364192289228481325742926982285101070933800677948356619497302006966769418240 : Int) = (-113549119429304625439855987449447091954265917481467190406842437325879213072276942242978184032377925524194676703653956522915124054146916709036272001087866628357 : Int) * 780229752971211682897100443300061702771896233641201123783845602742707031100435147628234436339862429680292828479234353562501189079742512655 * 2958165067525968947796600381261154084277455069263440786381270296451994147679959742990203669108907976749903318083081667068163084474459153688682193245980678160384 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) = N3.frac (-113549119429304625439855987449447091954265917481467190406842437325879213072276942242978184032377925524194676703653956522915124054146916709036272001087866628357) (448206828413025598151000057766841527920826525645975876724434893401817295103024203483364192289228481325742926982285101070933800677948356619497302006966769418240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (448206828413025598151000057766841527920826525645975876724434893401817295103024203483364192289228481325742926982285101070933800677948356619497302006966769418240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (853444479393 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-113549119429304625439855987449447091954265917481467190406842437325879213072276942242978184032377925524194676703653956522915124054146916709036272001087866628357 : Int) * 853444479393 + (1 : Int) * 448206828413025598151000057766841527920826525645975876724434893401817295103024203483364192289228481325742926982285101070933800677948356619497302006966769418240) * (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 : Int) = (-3747120941149721898389416407449344756754948569090114941626265064902471070838781646384382705276337342080303523390001068223683091065642498126297920570116824402341 : Int) * 448206828413025598151000057766841527920826525645975876724434893401817295103024203483364192289228481325742926982285101070933800677948356619497302006966769418240 * 853444479393 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogUp - q11EdgeS005G030082F03LogDown) / q11EdgeS005G030082F03LogDown)) = N3.frac (-3747120941149721898389416407449344756754948569090114941626265064902471070838781646384382705276337342080303523390001068223683091065642498126297920570116824402341) (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3747120941149721898389416407449344756754948569090114941626265064902471070838781646384382705276337342080303523390001068223683091065642498126297920570116824402341 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920) * (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 : Int) = (3553557832964056991689028727931697557522633711179098012573540935600131668025270474727145291769235915950226286723602243943077075820420949423061498387474592062050300473185909099 : Int) * 14790825337629844738983001906305770421387275346317203931906351482259970738399798714951018345544539883749516590415408335340815422372295768443410966229903390801920 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogUp - q11EdgeS005G030082F03LogDown) / q11EdgeS005G030082F03LogDown)) + ((q11EdgeS005G030082F03LogK : Rat) * L2.hi)) = N3.frac (3553557832964056991689028727931697557522633711179098012573540935600131668025270474727145291769235915950226286723602243943077075820420949423061498387474592062050300473185909099) (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2769942278372 : Int) * 1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 ≤ (3553557832950840488954522697326184344513703980693278552813066590679166428719954584133504878284402211656297414491246126467342654535892628058347441391614618806907741053084780181 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3553557832950840488954522697326184344513703980693278552813066590679166428719954584133504878284402211656297414491246126467342654535892628058347441391614618806907741053084780181 : Int) * 1099511627776 < ((2769942278372 : Int)+1) * 1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogK : Rat) * L2.lo))) = N3.frac (2769942278372) 1099511627776 := root129_rdn_cert (2769942278372 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2769942278384 : Int)-1) * 1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 < (3553557832964056991689028727931697557522633711179098012573540935600131668025270474727145291769235915950226286723602243943077075820420949423061498387474592062050300473185909099 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3553557832964056991689028727931697557522633711179098012573540935600131668025270474727145291769235915950226286723602243943077075820420949423061498387474592062050300473185909099 : Int) * 1099511627776 ≤ (2769942278384 : Int) * 1410563024294838403604793730383469621790626082069130318823466442323681901779155608649350962213949192404700907746830781492311041104535652965870949385633792000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogUp - q11EdgeS005G030082F03LogDown) / q11EdgeS005G030082F03LogDown)) + ((q11EdgeS005G030082F03LogK : Rat) * L2.hi))) = N3.frac (2769942278384) 1099511627776 := root129_rup_cert (2769942278384 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082F03LogPositive.lo = N3.frac (692485569593) (274877906944) := by simp only [q11EdgeS005G030082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082F03LogPositive.hi = N3.frac (173121392399) (68719476736) := by simp only [q11EdgeS005G030082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2769942278372 : Int) * 274877906944 = (692485569593 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogK : Rat) * L2.lo))) = q11EdgeS005G030082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2769942278384 : Int) * 68719476736 = (173121392399 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082F03LogY * q11EdgeS005G030082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F03LogY) * q11EdgeS005G030082F03LogP6) / ((1 : Rat) - (q11EdgeS005G030082F03LogY ^ 2))))) + ((q11EdgeS005G030082F03LogUp - q11EdgeS005G030082F03LogDown) / q11EdgeS005G030082F03LogDown)) + ((q11EdgeS005G030082F03LogK : Rat) * L2.hi))) = q11EdgeS005G030082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082F03LogValue : QI := ⟨((692485569593 : Rat) / 274877906944), ((173121392399 : Rat) / 68719476736)⟩
theorem q11EdgeS005G030082F03LogValue_exact : logI q11EdgeS005G030082F03LogArgument = q11EdgeS005G030082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082F03LogArgument q11EdgeS005G030082F03LogK q11EdgeS005G030082F03LogPositive q11EdgeS005G030082F03LogValue q11EdgeS005G030082F03LogK_exact q11EdgeS005G030082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F03LogArgument = N3.frac (6808173303963865892387897335601132187445144521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (6808173303963865892387897335601132187445144521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F03LogPositive.lo = N3.frac (692485569593) (274877906944) := by simp only [q11EdgeS005G030082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082F03LogPositive.hi = N3.frac (173121392399) (68719476736) := by simp only [q11EdgeS005G030082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082F03LogValue.lo = N3.frac (692485569593) (274877906944) := by simp only [q11EdgeS005G030082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082F03LogValue.hi = N3.frac (173121392399) (68719476736) := by simp only [q11EdgeS005G030082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (692485569593 : Int) * 274877906944 = (692485569593 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F03LogPositive.lo = q11EdgeS005G030082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (173121392399 : Int) * 68719476736 = (173121392399 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082F03LogPositive.hi = q11EdgeS005G030082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082F03AtanMagnitude : Rat := ((27208839148833413235487 : Rat) / 4017806940775000000000)
def q11EdgeS005G030082F03AtanReduced : Rat := ((4017806940775000000000 : Rat) / 27208839148833413235487)
def q11EdgeS005G030082F03AtanRatio : Rat := ((-11137611385733413235487 : Rat) / 112853163536108652941948)
def q11EdgeS005G030082F03AtanDown : Rat := ((-13564011899 : Rat) / 137438953472)
def q11EdgeS005G030082F03AtanUp : Rat := ((-108512095191 : Rat) / 1099511627776)
def q11EdgeS005G030082F03AtanIndex : Nat := 1
theorem q11EdgeS005G030082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082F03AtanArgument = q11EdgeS005G030082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082F03AtanArgument = N3.frac (27208839148833413235487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4017806940775000000000 ≤ (27208839148833413235487 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G030082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082F03AtanMagnitude = N3.frac (27208839148833413235487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27208839148833413235487 : Int) * 4017806940775000000000 = (27208839148833413235487 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F03AtanArgument = q11EdgeS005G030082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082F03AtanMagnitude = q11EdgeS005G030082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G030082F03AtanMagnitude = N3.frac (27208839148833413235487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4017806940775000000000 < (27208839148833413235487 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4017806940775000000000 * (27208839148833413235487 : Int) = (4017806940775000000000 : Int) * 1 * (27208839148833413235487 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082F03AtanMagnitude) = N3.frac (4017806940775000000000) (27208839148833413235487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082F03AtanReduced = N3.frac (4017806940775000000000) (27208839148833413235487) := by simp only [q11EdgeS005G030082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4017806940775000000000 : Int) * 27208839148833413235487 = (4017806940775000000000 : Int) * 27208839148833413235487 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082F03AtanMagnitude) = q11EdgeS005G030082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082F03AtanIndex_exact : atIdx q11EdgeS005G030082F03AtanReduced = q11EdgeS005G030082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G030082F03AtanReduced = N3.frac (4017806940775000000000) (27208839148833413235487) := by simp only [q11EdgeS005G030082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (27208839148833413235487 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 27208839148833413235487 ≤ (4017806940775000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27208839148833413235487 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4017806940775000000000 : Int) * 8 < (3 : Int) * 27208839148833413235487 := by decide +kernel
  have hBridge25 : q11EdgeS005G030082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G030082F03AtanIndex]
theorem q11EdgeS005G030082F03AtanRatio_exact : (q11EdgeS005G030082F03AtanReduced - (q11EdgeS005G030082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082F03AtanReduced * ((q11EdgeS005G030082F03AtanIndex : Rat) / 4)) = q11EdgeS005G030082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G030082F03AtanReduced = N3.frac (4017806940775000000000) (27208839148833413235487) := by simp only [q11EdgeS005G030082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G030082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G030082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108835356595333652941948 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4017806940775000000000 : Int) * 4 - (1 : Int) * 27208839148833413235487) * (108835356595333652941948 : Int) = (-11137611385733413235487 : Int) * 27208839148833413235487 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082F03AtanReduced - ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11137611385733413235487) (108835356595333652941948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4017806940775000000000 : Int) * (1 : Int) * (27208839148833413235487 : Int) = (1004451735193750000000 : Int) * 27208839148833413235487 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F03AtanReduced * ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1004451735193750000000) (27208839148833413235487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 27208839148833413235487 + (1004451735193750000000 : Int) * 1) * (27208839148833413235487 : Int) = (28213290884027163235487 : Int) * 1 * 27208839148833413235487 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082F03AtanReduced * ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28213290884027163235487) (27208839148833413235487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108835356595333652941948 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (27208839148833413235487 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112853163536108652941948 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28213290884027163235487 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11137611385733413235487 : Int) * 27208839148833413235487 * (112853163536108652941948 : Int) = (-11137611385733413235487 : Int) * 108835356595333652941948 * (28213290884027163235487 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082F03AtanReduced - ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F03AtanReduced * ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11137611385733413235487) (112853163536108652941948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082F03AtanRatio = N3.frac (-11137611385733413235487) (112853163536108652941948) := by simp only [q11EdgeS005G030082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (112853163536108652941948 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (112853163536108652941948 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-11137611385733413235487 : Int) * 112853163536108652941948 = (-11137611385733413235487 : Int) * 112853163536108652941948 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082F03AtanReduced - ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F03AtanReduced * ((q11EdgeS005G030082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082F03AtanDown_exact : rdn q11EdgeS005G030082F03AtanRatio = q11EdgeS005G030082F03AtanDown := by
  have hBridge1 : q11EdgeS005G030082F03AtanRatio = N3.frac (-11137611385733413235487) (112853163536108652941948) := by simp only [q11EdgeS005G030082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (112853163536108652941948 : Nat) := by decide +kernel
  have hInt3 : (-108512095192 : Int) * 112853163536108652941948 ≤ (-11137611385733413235487 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11137611385733413235487 : Int) * 1099511627776 < ((-108512095192 : Int)+1) * 112853163536108652941948 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082F03AtanRatio) = N3.frac (-108512095192) 1099511627776 := root129_rdn_cert (-108512095192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-108512095192 : Int) * 137438953472 = (-13564011899 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082F03AtanRatio) = q11EdgeS005G030082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082F03AtanUp_exact : rup q11EdgeS005G030082F03AtanRatio = q11EdgeS005G030082F03AtanUp := by
  have hBridge1 : q11EdgeS005G030082F03AtanRatio = N3.frac (-11137611385733413235487) (112853163536108652941948) := by simp only [q11EdgeS005G030082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (112853163536108652941948 : Nat) := by decide +kernel
  have hInt3 : ((-108512095191 : Int)-1) * 112853163536108652941948 < (-11137611385733413235487 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-11137611385733413235487 : Int) * 1099511627776 ≤ (-108512095191 : Int) * 112853163536108652941948 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082F03AtanRatio) = N3.frac (-108512095191) 1099511627776 := root129_rup_cert (-108512095191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F03AtanUp = N3.frac (-108512095191) (1099511627776) := by simp only [q11EdgeS005G030082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-108512095191 : Int) * 1099511627776 = (-108512095191 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082F03AtanRatio) = q11EdgeS005G030082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082F03AtanH0 : Rat := ((8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G030082F03AtanH1 : Rat := ((146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G030082F03AtanH2 : Rat := ((4638559642442698719834244288634799097245208650854018833906544893066477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G030082F03AtanH3 : Rat := ((35058912533237509912316684858949025666865420239 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G030082F03AtanH4 : Rat := ((206128283477098467126815 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G030082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F03AtanP1 : Rat := ((183982418796213586201 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G030082F03AtanP2 : Rat := ((33849530426105326301378902887057257612401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G030082F03AtanP3 : Rat := ((6227718482910884267395872771116158759005214316812107060078601 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G030082F03AtanP4 : Rat := ((1145790710067830233162377531689649925790383019662508903035688210237551863148984801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G030082F03AtanP5 : Rat := ((210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G030082F03AtanP6 : Rat := ((38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G030082F03AtanH6_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 6 0 = q11EdgeS005G030082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082F03AtanH5_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 5 1 = q11EdgeS005G030082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-183982418796213586201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH6)) = q11EdgeS005G030082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F03AtanDown ^ 2) 5 0 q11EdgeS005G030082F03AtanH6 q11EdgeS005G030082F03AtanH5 q11EdgeS005G030082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdba4c62bd73a32d : q11EdgeS005G030082F03AtanH4 = N3.frac (206128283477098467126815) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanH4_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 4 2 = q11EdgeS005G030082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH4 = N3.frac (206128283477098467126815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fdba4c62bd73a32d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-183982418796213586201 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-183982418796213586201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH5) = N3.frac (-183982418796213586201) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-183982418796213586201 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206128283477098467126815 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH5)) = N3.frac (206128283477098467126815) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206128283477098467126815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206128283477098467126815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH5)) = q11EdgeS005G030082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F03AtanDown ^ 2) 4 1 q11EdgeS005G030082F03AtanH5 q11EdgeS005G030082F03AtanH4 q11EdgeS005G030082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6eaf73f3b45e63f : q11EdgeS005G030082F03AtanH3 = N3.frac (35058912533237509912316684858949025666865420239) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanH3_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 3 3 = q11EdgeS005G030082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH3 = N3.frac (35058912533237509912316684858949025666865420239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c6eaf73f3b45e63f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F03AtanH4 = N3.frac (206128283477098467126815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fdba4c62bd73a32d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-183982418796213586201 : Int) * (206128283477098467126815 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-37923980176428163410841840703711279801079815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH4) = N3.frac (-37923980176428163410841840703711279801079815) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-37923980176428163410841840703711279801079815 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35058912533237509912316684858949025666865420239 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH4)) = N3.frac (35058912533237509912316684858949025666865420239) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35058912533237509912316684858949025666865420239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35058912533237509912316684858949025666865420239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH4)) = q11EdgeS005G030082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F03AtanDown ^ 2) 3 2 q11EdgeS005G030082F03AtanH4 q11EdgeS005G030082F03AtanH3 q11EdgeS005G030082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46c47cf7930bf0aa : q11EdgeS005G030082F03AtanH2 = N3.frac (4638559642442698719834244288634799097245208650854018833906544893066477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanH2_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 2 4 = q11EdgeS005G030082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH2 = N3.frac (4638559642442698719834244288634799097245208650854018833906544893066477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_46c47cf7930bf0aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F03AtanH3 = N3.frac (35058912533237509912316684858949025666865420239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c6eaf73f3b45e63f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-183982418796213586201 : Int) * (35058912533237509912316684858949025666865420239 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6450223528229924918363215038270383392485324070227069688931116522039 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH3) = N3.frac (-6450223528229924918363215038270383392485324070227069688931116522039) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6450223528229924918363215038270383392485324070227069688931116522039 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4638559642442698719834244288634799097245208650854018833906544893066477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH3)) = N3.frac (4638559642442698719834244288634799097245208650854018833906544893066477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4638559642442698719834244288634799097245208650854018833906544893066477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4638559642442698719834244288634799097245208650854018833906544893066477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH3)) = q11EdgeS005G030082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F03AtanDown ^ 2) 2 3 q11EdgeS005G030082F03AtanH3 q11EdgeS005G030082F03AtanH2 q11EdgeS005G030082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7278b25b9f677962 : q11EdgeS005G030082F03AtanH1 = N3.frac (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanH1_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 1 5 = q11EdgeS005G030082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH1 = N3.frac (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7278b25b9f677962
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F03AtanH2 = N3.frac (4638559642442698719834244288634799097245208650854018833906544893066477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_46c47cf7930bf0aa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-183982418796213586201 : Int) * (4638559642442698719834244288634799097245208650854018833906544893066477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-853413422747107344637138258793535670196006162121405069840653752529848156995047712062883877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH2) = N3.frac (-853413422747107344637138258793535670196006162121405069840653752529848156995047712062883877) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-853413422747107344637138258793535670196006162121405069840653752529848156995047712062883877 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH2)) = N3.frac (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH2)) = q11EdgeS005G030082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F03AtanDown ^ 2) 1 4 q11EdgeS005G030082F03AtanH2 q11EdgeS005G030082F03AtanH1 q11EdgeS005G030082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23d1dbadaafabefd : q11EdgeS005G030082F03AtanH0 = N3.frac (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanH0_exact : hsum (-q11EdgeS005G030082F03AtanDown ^ 2) 0 6 = q11EdgeS005G030082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge8 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (-183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F03AtanH0 = N3.frac (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_23d1dbadaafabefd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F03AtanH1 = N3.frac (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7278b25b9f677962
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-183982418796213586201 : Int) * (146195121118898607007866284873258450330706868505638368022955734935239551919670820765551114203 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-26897331999660372885306795712695478126792138819015343786614142412731074176084243493468143170818635733741935912803 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH1) = N3.frac (-26897331999660372885306795712695478126792138819015343786614142412731074176084243493468143170818635733741935912803) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-26897331999660372885306795712695478126792138819015343786614142412731074176084243493468143170818635733741935912803 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH1)) = N3.frac (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F03AtanDown ^ 2)) * q11EdgeS005G030082F03AtanH1)) = q11EdgeS005G030082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F03AtanDown ^ 2) 0 5 q11EdgeS005G030082F03AtanH1 q11EdgeS005G030082F03AtanH0 q11EdgeS005G030082F03AtanH1_exact hBridge33
theorem q11EdgeS005G030082F03AtanP0_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8eda5be317750098 : q11EdgeS005G030082F03AtanP1 = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanP1_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP1 = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8eda5be317750098
  have hBridge2 : q11EdgeS005G030082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge10 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (183982418796213586201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F03AtanP0 * (q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183982418796213586201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (183982418796213586201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F03AtanP0 * (q11EdgeS005G030082F03AtanDown ^ 2)) = q11EdgeS005G030082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03AtanDown ^ 2) 0 q11EdgeS005G030082F03AtanP0 q11EdgeS005G030082F03AtanP1 q11EdgeS005G030082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d181c1f0981b5a3a : q11EdgeS005G030082F03AtanP2 = N3.frac (33849530426105326301378902887057257612401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanP2_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP2 = N3.frac (33849530426105326301378902887057257612401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d181c1f0981b5a3a
  have hBridge2 : q11EdgeS005G030082F03AtanP1 = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8eda5be317750098
  have hBridge3 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge10 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183982418796213586201 : Int) * (183982418796213586201 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (33849530426105326301378902887057257612401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F03AtanP1 * (q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (33849530426105326301378902887057257612401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33849530426105326301378902887057257612401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (33849530426105326301378902887057257612401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F03AtanP1 * (q11EdgeS005G030082F03AtanDown ^ 2)) = q11EdgeS005G030082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03AtanDown ^ 2) 1 q11EdgeS005G030082F03AtanP1 q11EdgeS005G030082F03AtanP2 q11EdgeS005G030082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e439fa128445bc44 : q11EdgeS005G030082F03AtanP3 = N3.frac (6227718482910884267395872771116158759005214316812107060078601) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanP3_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP3 = N3.frac (6227718482910884267395872771116158759005214316812107060078601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e439fa128445bc44
  have hBridge2 : q11EdgeS005G030082F03AtanP2 = N3.frac (33849530426105326301378902887057257612401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d181c1f0981b5a3a
  have hBridge3 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge10 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33849530426105326301378902887057257612401 : Int) * (183982418796213586201 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6227718482910884267395872771116158759005214316812107060078601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F03AtanP2 * (q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (6227718482910884267395872771116158759005214316812107060078601) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6227718482910884267395872771116158759005214316812107060078601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6227718482910884267395872771116158759005214316812107060078601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F03AtanP2 * (q11EdgeS005G030082F03AtanDown ^ 2)) = q11EdgeS005G030082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03AtanDown ^ 2) 2 q11EdgeS005G030082F03AtanP2 q11EdgeS005G030082F03AtanP3 q11EdgeS005G030082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c0abcab0fadb27e : q11EdgeS005G030082F03AtanP4 = N3.frac (1145790710067830233162377531689649925790383019662508903035688210237551863148984801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanP4_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP4 = N3.frac (1145790710067830233162377531689649925790383019662508903035688210237551863148984801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3c0abcab0fadb27e
  have hBridge2 : q11EdgeS005G030082F03AtanP3 = N3.frac (6227718482910884267395872771116158759005214316812107060078601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e439fa128445bc44
  have hBridge3 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge10 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6227718482910884267395872771116158759005214316812107060078601 : Int) * (183982418796213586201 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1145790710067830233162377531689649925790383019662508903035688210237551863148984801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F03AtanP3 * (q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (1145790710067830233162377531689649925790383019662508903035688210237551863148984801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1145790710067830233162377531689649925790383019662508903035688210237551863148984801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1145790710067830233162377531689649925790383019662508903035688210237551863148984801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F03AtanP3 * (q11EdgeS005G030082F03AtanDown ^ 2)) = q11EdgeS005G030082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03AtanDown ^ 2) 3 q11EdgeS005G030082F03AtanP3 q11EdgeS005G030082F03AtanP4 q11EdgeS005G030082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9790b394a1b547c : q11EdgeS005G030082F03AtanP5 = N3.frac (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanP5_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP5 = N3.frac (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e9790b394a1b547c
  have hBridge2 : q11EdgeS005G030082F03AtanP4 = N3.frac (1145790710067830233162377531689649925790383019662508903035688210237551863148984801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3c0abcab0fadb27e
  have hBridge3 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge10 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1145790710067830233162377531689649925790383019662508903035688210237551863148984801 : Int) * (183982418796213586201 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F03AtanP4 * (q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F03AtanP4 * (q11EdgeS005G030082F03AtanDown ^ 2)) = q11EdgeS005G030082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03AtanDown ^ 2) 4 q11EdgeS005G030082F03AtanP4 q11EdgeS005G030082F03AtanP5 q11EdgeS005G030082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03043f79ec34cea7 : q11EdgeS005G030082F03AtanP6 = N3.frac (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanP6_exact : (q11EdgeS005G030082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G030082F03AtanP6 = N3.frac (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_03043f79ec34cea7
  have hBridge2 : q11EdgeS005G030082F03AtanP5 = N3.frac (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e9790b394a1b547c
  have hBridge3 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13564011899 : Int) * (-13564011899 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (183982418796213586201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F03AtanDown ^ 2) = (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanDown) := pow_two q11EdgeS005G030082F03AtanDown
  have hBridge10 : (q11EdgeS005G030082F03AtanDown ^ 2) = N3.frac (183982418796213586201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210805346272510480609615350818200030578517919471464315409895167608733031543891729009811183156652331001 : Int) * (183982418796213586201 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F03AtanP5 * (q11EdgeS005G030082F03AtanDown ^ 2)) = N3.frac (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F03AtanP5 * (q11EdgeS005G030082F03AtanDown ^ 2)) = q11EdgeS005G030082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F03AtanDown ^ 2) 5 q11EdgeS005G030082F03AtanP5 q11EdgeS005G030082F03AtanP6 q11EdgeS005G030082F03AtanP5_exact hBridge19
def q11EdgeS005G030082F03AtanSeries : QI := ⟨((-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091 : Rat) / (45045 * 2 ^ 481)), ((-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G030082F03AtanShifted : QI := ⟨((3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G030082F03AtanPositive : QI := ⟨((38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029 : Rat) / (4295825958251953125 * 2 ^ 481)), ((38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G030082F03AtanValue : QI := ⟨((391478444149 : Rat) / 274877906944), ((782956888299 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4e70998659349b06 : q11EdgeS005G030082F03AtanSeries.lo = N3.frac (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e704cecdd9ab26d1 : q11EdgeS005G030082F03AtanSeries.hi = N3.frac (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanSeries_exact : atser q11EdgeS005G030082F03AtanRatio = q11EdgeS005G030082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082F03AtanRatio q11EdgeS005G030082F03AtanDown q11EdgeS005G030082F03AtanUp q11EdgeS005G030082F03AtanH0 q11EdgeS005G030082F03AtanP6 q11EdgeS005G030082F03AtanSeries
    q11EdgeS005G030082F03AtanDown_exact q11EdgeS005G030082F03AtanUp_exact q11EdgeS005G030082F03AtanH0_exact q11EdgeS005G030082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F03AtanDown = N3.frac (-13564011899) (137438953472) := by simp only [q11EdgeS005G030082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F03AtanUp = N3.frac (-108512095191) (1099511627776) := by simp only [q11EdgeS005G030082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F03AtanH0 = N3.frac (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_23d1dbadaafabefd
  have hBridge7 : q11EdgeS005G030082F03AtanP6 = N3.frac (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_03043f79ec34cea7
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-13564011899 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13564011899 : Int) * (8306107518495143732983032678591358588926509653915528888662167391138991700374564851266690094938082285616048468531357 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-112664141215241492167897134017519030458775026582248605786691884684539070586742840399528549670085587790337197972520053402616943 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanH0) = N3.frac (-112664141215241492167897134017519030458775026582248605786691884684539070586742840399528549670085587790337197972520053402616943) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G030082F03AtanDown) = N3.frac (13564011899) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13564011899) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13564011899 : Int) * (38784477502389845898878323882990631191649431607378900123743103120481999743124774084994296491565997497933340454052298117201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) = N3.frac (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) / (13 : Rat)) = N3.frac (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-112664141215241492167897134017519030458775026582248605786691884684539070586742840399528549670085587790337197972520053402616943 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanH0) - (((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) / (13 : Rat))) = N3.frac (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-112664141215241492167897134017519030458775026582248605786691884684539070586742840399528549670085587790337197972520053402616943 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (526073114338913670709161935902060805189053439759074097479984023145401875131059379130549474958735143205772057827583434430009660574699 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27666150943397925224900909100364108304174012300520394529409493502404825049358195679984343368863691649357538623468552148095702272644070821211101737021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanH0) + (((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) / (13 : Rat))) = N3.frac (-27666150943397925224900909100364108304174012300520394529409493502404825049358195679984343368863691649357538623468552148095702272644070821211101737021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-108512095191 : Int) * 137438953472 - (-13564011899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G030082F03AtanUp - q11EdgeS005G030082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-27666150943397925224900909100364108304174012300520394529409493502404825049358195679984343368863691649357538623468552148095702272644070821211101737021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanH0) + (((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F03AtanUp - q11EdgeS005G030082F03AtanDown)) = N3.frac (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G030082F03AtanSeries.lo = N3.frac (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e70998659349b06
  have hBridge53 : q11EdgeS005G030082F03AtanSeries.hi = N3.frac (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e704cecdd9ab26d1
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanH0) - (((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) / (13 : Rat))) = q11EdgeS005G030082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G030082F03AtanDown * q11EdgeS005G030082F03AtanH0) + (((-q11EdgeS005G030082F03AtanDown) * q11EdgeS005G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F03AtanUp - q11EdgeS005G030082F03AtanDown)) = q11EdgeS005G030082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ca68507d62d47915 : q11EdgeS005G030082F03AtanShifted.lo = N3.frac (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1c68f20eda35c38 : q11EdgeS005G030082F03AtanShifted.hi = N3.frac (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanShifted_exact : atanS q11EdgeS005G030082F03AtanReduced = q11EdgeS005G030082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082F03AtanReduced q11EdgeS005G030082F03AtanRatio q11EdgeS005G030082F03AtanIndex q11EdgeS005G030082F03AtanSeries q11EdgeS005G030082F03AtanShifted
    q11EdgeS005G030082F03AtanIndex_exact q11EdgeS005G030082F03AtanRatio_exact q11EdgeS005G030082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F03AtanSeries.lo = N3.frac (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e70998659349b06
  have hBridge9 : q11EdgeS005G030082F03AtanSeries.hi = N3.frac (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e704cecdd9ab26d1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-27666150943401570911583277772102122796389813581900354669747023885900361338638593314979001610361066357219002658010968148456447425844670788158884401091 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G030082F03AtanSeries.lo) = N3.frac (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-27666150943142140456651724628607902906312175079817583786501991611581545939810602736757249544986908244049714562447579118519497116511132804567656837181 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G030082F03AtanSeries.hi) = N3.frac (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082F03AtanShifted.lo = N3.frac (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ca68507d62d47915
  have hBridge21 : q11EdgeS005G030082F03AtanShifted.hi = N3.frac (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e1c68f20eda35c38
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G030082F03AtanSeries.lo) = q11EdgeS005G030082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G030082F03AtanSeries.hi) = q11EdgeS005G030082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e4b8b62380005d4f : q11EdgeS005G030082F03AtanPositive.lo = N3.frac (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e0988bea0fd9c19 : q11EdgeS005G030082F03AtanPositive.hi = N3.frac (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F03AtanPositive_exact : atanP q11EdgeS005G030082F03AtanMagnitude = q11EdgeS005G030082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082F03AtanMagnitude q11EdgeS005G030082F03AtanReduced q11EdgeS005G030082F03AtanShifted q11EdgeS005G030082F03AtanPositive
    q11EdgeS005G030082F03AtanReduced_exact q11EdgeS005G030082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F03AtanMagnitude = N3.frac (27208839148833413235487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4017806940775000000000 < (27208839148833413235487 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082F03AtanShifted.lo = N3.frac (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ca68507d62d47915
  have hBridge24 : q11EdgeS005G030082F03AtanShifted.hi = N3.frac (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e1c68f20eda35c38
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3932117309604453697163104853261484874956002916560657846916711542910937597780669299447799189693625397402445606759548743814335068522319195233755352677961053041182291 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F03AtanShifted.hi) = N3.frac (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3932117309579712480933281760105609156807964558735673907916122678807220756961330169121809319119179340788278884536899263633544365150985784121491732285362503842412973 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F03AtanShifted.lo) = N3.frac (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082F03AtanPositive.lo = N3.frac (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e4b8b62380005d4f
  have hBridge46 : q11EdgeS005G030082F03AtanPositive.hi = N3.frac (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3e0988bea0fd9c19
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F03AtanShifted.hi) = q11EdgeS005G030082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F03AtanShifted.lo) = q11EdgeS005G030082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082F03AtanValue_exact : atanI q11EdgeS005G030082F03AtanArgument = q11EdgeS005G030082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082F03AtanArgument q11EdgeS005G030082F03AtanMagnitude q11EdgeS005G030082F03AtanPositive q11EdgeS005G030082F03AtanValue
    q11EdgeS005G030082F03AtanMagnitude_exact q11EdgeS005G030082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F03AtanArgument = N3.frac (27208839148833413235487) (4017806940775000000000) := by simp only [q11EdgeS005G030082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4017806940775000000000 ≤ (27208839148833413235487 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G030082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F03AtanPositive.lo = N3.frac (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e4b8b62380005d4f
  have hBridge10 : q11EdgeS005G030082F03AtanPositive.hi = N3.frac (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3e0988bea0fd9c19
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1565913776596 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10382468954619971021287460421409022783998629494072467082088919365542139360843292587736793522912255739459619015132870532540096338355104440728706136928423523337109504 rfl
  have hInt13 : (38198174709788522901980204992606646607263598566254259548323519740826833037171327704304178614983323168002803686926394912805283519087796333657107293504788658662554029 : Int) * 1099511627776 < ((1565913776596 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16438507960545714644336022705428359769568418261425203185102152191755542442886020758805410077493436521453162530957019247185065035636583488734077863071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS005G030082F03AtanPositive.lo) = N3.frac (1565913776596) 1099511627776 := root129_rdn_cert (1565913776596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1565913776598 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10764747116914944160677883589018409077464823241767190372124260191575165958305654214039903144570168720242952876966108469923648190633187766268308679050480458705928191 rfl
  have hInt17 : (38198174709813264118344132970338350753739754339713430400091943843708038229326622192416656894576415791349681427151072854290638130189579193667996720767345647508637267 : Int) * 1099511627776 ≤ (1565913776598 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16056229798250741504945599537818973476102224513730479895066811365722515845423659132502300455835523540669828669123781309801513183358500163194475320949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS005G030082F03AtanPositive.hi) = N3.frac (1565913776598) 1099511627776 := root129_rup_cert (1565913776598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G030082F03AtanValue.lo = N3.frac (391478444149) (274877906944) := by simp only [q11EdgeS005G030082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G030082F03AtanValue.hi = N3.frac (782956888299) (549755813888) := by simp only [q11EdgeS005G030082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1565913776596 : Int) * 274877906944 = (391478444149 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G030082F03AtanPositive.lo) = q11EdgeS005G030082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1565913776598 : Int) * 549755813888 = (782956888299 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G030082F03AtanPositive.hi) = q11EdgeS005G030082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G030082F03 : EV := ⟨⟨((28145862989 : Rat) / 17179869184), ((1801335231319 : Rat) / 1099511627776)⟩, ⟨((692485569593 : Rat) / 549755813888), ((173121392399 : Rat) / 137438953472)⟩, ⟨((391478444149 : Rat) / 274877906944), ((782956888299 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G030082F03AtU_exact : edge q11EdgeS005G030082F03U q11EdgeS005G030082Y = q11EdgeS005G030082F03 := by
  refine q11Edge082_exact q11EdgeS005G030082F03U q11EdgeS005G030082Y q11EdgeS005G030082F03LogArgument q11EdgeS005G030082F03AtanArgument q11EdgeS005G030082F03LogValue q11EdgeS005G030082F03AtanValue q11EdgeS005G030082F03
    q11EdgeS005G030082F03LogArgument_exact q11EdgeS005G030082F03AtanArgument_exact q11EdgeS005G030082F03LogValue_exact q11EdgeS005G030082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F03U = N3.frac (81626517446500239706461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23413567211923171445000 ≤ (81626517446500239706461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G030082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082F03LogValue.lo = N3.frac (692485569593) (274877906944) := by simp only [q11EdgeS005G030082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082F03LogValue.hi = N3.frac (173121392399) (68719476736) := by simp only [q11EdgeS005G030082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (692485569593 : Int) * (549755813888 : Int) = (692485569593 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) = N3.frac (692485569593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (173121392399 : Int) * (137438953472 : Int) = (173121392399 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) = N3.frac (173121392399) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082F03AtanValue.lo = N3.frac (391478444149) (274877906944) := by simp only [q11EdgeS005G030082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082F03AtanValue.hi = N3.frac (782956888299) (549755813888) := by simp only [q11EdgeS005G030082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((692485569593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (142729755705 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) - (1 : Rat)) = N3.frac (142729755705) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2574348939722442819094427205632000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (81626517446500239706461 : Int) * (142729755705 : Int) * (2574348939722442819094427205632000 : Int) = (2330106578837779924105423888022001 : Int) * 23413567211923171445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) - (1 : Rat))) = N3.frac (2330106578837779924105423888022001) (2574348939722442819094427205632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (391478444149 : Int) * (20112101091581584524175212544 : Int) = (14745795094365472390082578125 : Int) * 4682713442384634289 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.lo) = N3.frac (14745795094365472390082578125) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2574348939722442819094427205632000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2574348939722442819094427205632000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2330106578837779924105423888022001 : Int) * 20112101091581584524175212544 + (14745795094365472390082578125 : Int) * 2574348939722442819094427205632000) * (2574348939722442819094427205632000 : Int) = (4217568350916560390035993888022001 : Int) * 2574348939722442819094427205632000 * 20112101091581584524175212544 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.lo)) = N3.frac (4217568350916560390035993888022001) (2574348939722442819094427205632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((173121392399 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (35682438927 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) - (1 : Rat)) = N3.frac (35682438927) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (81626517446500239706461 : Int) * (35682438927 : Int) * (3217936174653053523868034007040000 : Int) = (2912633223608444793216655039807347 : Int) * 23413567211923171445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) - (1 : Rat))) = N3.frac (2912633223608444793216655039807347) (3217936174653053523868034007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (782956888299 : Int) * (40224202183163169048350425088 : Int) = (29491590188768611720234921875 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.hi) = N3.frac (29491590188768611720234921875) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2912633223608444793216655039807347 : Int) * 40224202183163169048350425088 + (29491590188768611720234921875 : Int) * 3217936174653053523868034007040000) * (3217936174653053523868034007040000 : Int) = (5271960438709933730835448789807347 : Int) * 3217936174653053523868034007040000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.hi)) = N3.frac (5271960438709933730835448789807347) (3217936174653053523868034007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2574348939722442819094427205632000 : Nat) := by decide +kernel
  have hInt79 : (1801335231296 : Int) * 2574348939722442819094427205632000 ≤ (4217568350916560390035993888022001 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4217568350916560390035993888022001 : Int) * 1099511627776 < ((1801335231296 : Int)+1) * 2574348939722442819094427205632000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.lo))) = N3.frac (1801335231296) 1099511627776 := root129_rdn_cert (1801335231296 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3217936174653053523868034007040000 : Nat) := by decide +kernel
  have hInt83 : ((1801335231319 : Int)-1) * 3217936174653053523868034007040000 < (5271960438709933730835448789807347 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5271960438709933730835448789807347 : Int) * 1099511627776 ≤ (1801335231319 : Int) * 3217936174653053523868034007040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.hi))) = N3.frac (1801335231319) 1099511627776 := root129_rup_cert (1801335231319 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082F03.g.lo = N3.frac (28145862989) (17179869184) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1801335231296 : Int) * 17179869184 = (28145862989 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.lo))) = q11EdgeS005G030082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082F03.g.hi = N3.frac (1801335231319) (1099511627776) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1801335231319 : Int) * 1099511627776 = (1801335231319 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F03AtanValue.hi))) = q11EdgeS005G030082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082F03.l.lo = N3.frac (692485569593) (549755813888) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (692485569593 : Int) * 549755813888 = (692485569593 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.lo) = q11EdgeS005G030082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082F03.l.hi = N3.frac (173121392399) (137438953472) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (173121392399 : Int) * 137438953472 = (173121392399 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F03LogValue.hi) = q11EdgeS005G030082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082F03.a.lo = N3.frac (391478444149) (274877906944) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (391478444149 : Int) * 274877906944 = (391478444149 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082F03AtanValue.lo = q11EdgeS005G030082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082F03.a.hi = N3.frac (782956888299) (549755813888) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (782956888299 : Int) * 549755813888 = (782956888299 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082F03AtanValue.hi = q11EdgeS005G030082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082F03_exact : edge (q11EdgeS005G030082X + frequencyEdge 3) q11EdgeS005G030082Y = q11EdgeS005G030082F03 := by
  rw [q11EdgeS005G030082F03U_exact]
  exact q11EdgeS005G030082F03AtU_exact

end Li2Lean.P0.Q11Data
end
